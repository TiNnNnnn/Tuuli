cmake_minimum_required(VERSION 3.20)
if(CMAKE_CURRENT_SOURCE_DIR STREQUAL CMAKE_SOURCE_DIR)
    project(tuuli_dsl LANGUAGES CXX C)
    set(CMAKE_EXPORT_COMPILE_COMMANDS ON)
    set(CMAKE_POSITION_INDEPENDENT_CODE ON)
endif()

option(PG_ORCA_BUNDLED_ANTLR4
    "Build the ANTLR4 C++ runtime from third_party/ and link statically"
    ON)

if(PG_ORCA_BUNDLED_ANTLR4)
    set(_antlr4_src "${CMAKE_CURRENT_SOURCE_DIR}/../third_party/antlr4/runtime/Cpp")
    if(NOT EXISTS "${_antlr4_src}/CMakeLists.txt")
        message(FATAL_ERROR
            "PG_ORCA_BUNDLED_ANTLR4=ON but ${_antlr4_src}/CMakeLists.txt is "
            "missing. Run: git submodule update --init --recursive")
    endif()

    # Force runtime options before adding its subdirectory (CACHE + FORCE, same
    # reason as xerces). Build only the static lib; disable demo/tests.
    set(ANTLR4_INSTALL       OFF CACHE BOOL "" FORCE)
    set(ANTLR_BUILD_CPP_TESTS OFF CACHE BOOL "" FORCE)
    set(WITH_DEMO            OFF CACHE BOOL "" FORCE)
    # The vendored runtime defaults to libc++ whenever Clang is used on Linux.
    # Linux CI and normal distro toolchains use Clang with libstdc++; forcing
    # libc++ there makes even standard headers such as <algorithm> unavailable
    # unless a second C++ standard library is installed.
    set(WITH_LIBCXX          OFF CACHE BOOL
        "Build the bundled ANTLR runtime with libc++ instead of libstdc++")
    # ANTLR 4.8 declares cmake_minimum_required(VERSION 2.8). CMake 4 no
    # longer enables policies older than 3.5 unless this floor is explicit.
    set(CMAKE_POLICY_VERSION_MINIMUM 3.5 CACHE STRING
        "Oldest CMake policy version accepted by bundled dependencies")

    # ANTLR 4.8 explicitly selects OLD behavior for several CMake 3.x
    # policies. CMake 4 removed those OLD implementations, so merely raising
    # CMAKE_POLICY_VERSION_MINIMUM is insufficient and configuration aborts.
    # Keep the pinned runtime sources untouched: on CMake 4+, build a private
    # compatibility copy with the obsolete policy selections changed to NEW.
    set(_antlr4_build_src "${_antlr4_src}")
    if(CMAKE_VERSION VERSION_GREATER_EQUAL 4.0)
        set(_antlr4_build_src
            "${CMAKE_BINARY_DIR}/_deps/antlr4-runtime-cpp-src")
        file(COPY "${_antlr4_src}/" DESTINATION "${_antlr4_build_src}")
        file(READ "${_antlr4_build_src}/CMakeLists.txt" _antlr4_cmake)
        foreach(_policy CMP0042 CMP0045 CMP0054 CMP0059)
            string(REPLACE
                "CMAKE_POLICY(SET ${_policy} OLD)"
                "CMAKE_POLICY(SET ${_policy} NEW)"
                _antlr4_cmake "${_antlr4_cmake}")
        endforeach()
        file(WRITE "${_antlr4_build_src}/CMakeLists.txt" "${_antlr4_cmake}")
    endif()

    set(CMAKE_SKIP_INSTALL_RULES_BACKUP "${CMAKE_SKIP_INSTALL_RULES}")
    set(CMAKE_SKIP_INSTALL_RULES TRUE)
    add_subdirectory(
        "${_antlr4_build_src}"
        "${CMAKE_BINARY_DIR}/third_party/antlr4/runtime/Cpp"
        EXCLUDE_FROM_ALL)
    set(CMAKE_SKIP_INSTALL_RULES "${CMAKE_SKIP_INSTALL_RULES_BACKUP}")

    # The static runtime target is "antlr4_static".
    set_target_properties(antlr4_static PROPERTIES
        # ANTLR 4.8 defaults to the source tree's dist/, shared by all builds.
        ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_BINARY_DIR}/third_party/antlr4/lib"
        POSITION_INDEPENDENT_CODE ON
        CXX_VISIBILITY_PRESET     hidden
        VISIBILITY_INLINES_HIDDEN ON)

    set(ANTLR4_LIB     antlr4_static)
    # The runtime headers live under runtime/src; expose them to consumers.
    set(ANTLR4_INCLUDE "${_antlr4_build_src}/runtime/src")
    message(STATUS "ANTLR4 C++ runtime: bundled static build")
else()
    find_package(antlr4-runtime CONFIG REQUIRED)
    set(ANTLR4_LIB     antlr4_shared)
    set(ANTLR4_INCLUDE "")
    message(STATUS "ANTLR4 C++ runtime: system package")
endif()

find_package(Java COMPONENTS Runtime REQUIRED)

# Locate the ANTLR4 tool jar. Prefer an explicit -DANTLR4_JAR=..., then the
# environment, then a few well-known spots.
if(NOT ANTLR4_JAR)
    if(DEFINED ENV{ANTLR4_JAR})
        set(ANTLR4_JAR "$ENV{ANTLR4_JAR}")
    else()
        find_file(ANTLR4_JAR
            NAMES antlr-4.8-complete.jar antlr4-complete.jar antlr-complete.jar
            PATHS
                /usr/local/lib /usr/share/java /opt/antlr4
            DOC "Path to the ANTLR4 complete (tool) jar")
    endif()
endif()

if(NOT ANTLR4_JAR OR NOT EXISTS "${ANTLR4_JAR}")
    # A clean checkout must be buildable without an ignored local .cache.
    # Pin both the tool version and digest so CI does not execute an
    # unauthenticated, mutable download. An explicit ANTLR4_JAR still wins.
    set(_ANTLR4_DOWNLOAD_DIR "${CMAKE_BINARY_DIR}/_deps/antlr4-tool")
    set(_ANTLR4_DOWNLOAD_JAR
        "${_ANTLR4_DOWNLOAD_DIR}/antlr-4.8-complete.jar")
    file(MAKE_DIRECTORY "${_ANTLR4_DOWNLOAD_DIR}")
    message(STATUS "ANTLR4 tool jar not found locally; downloading 4.8")
    file(DOWNLOAD
        "https://www.antlr.org/download/antlr-4.8-complete.jar"
        "${_ANTLR4_DOWNLOAD_JAR}"
        EXPECTED_HASH
            "SHA256=73a49d6810d903aa4827ee32126937b85d3bebec0a8e679b0dd963cbcc49ba5a"
        TLS_VERIFY ON
        STATUS _ANTLR4_DOWNLOAD_STATUS
        LOG _ANTLR4_DOWNLOAD_LOG)
    list(GET _ANTLR4_DOWNLOAD_STATUS 0 _ANTLR4_DOWNLOAD_CODE)
    if(NOT _ANTLR4_DOWNLOAD_CODE EQUAL 0)
        message(FATAL_ERROR
            "Failed to download the pinned ANTLR4 4.8 tool jar: "
            "${_ANTLR4_DOWNLOAD_STATUS}\n${_ANTLR4_DOWNLOAD_LOG}\n"
            "Set -DANTLR4_JAR=/path/to/antlr-4.8-complete.jar for an offline build.")
    endif()
    set(ANTLR4_JAR "${_ANTLR4_DOWNLOAD_JAR}")
endif()
message(STATUS "ANTLR4 tool jar: ${ANTLR4_JAR}")

set(DSL_GRAMMAR "${CMAKE_CURRENT_SOURCE_DIR}/DSLRule.g4")
set(DSL_GENERATED_DIR "${CMAKE_BINARY_DIR}/generated/dsl")

# CDSLRuleCompiler reads typed contexts directly.
set(DSL_GENERATED_SRC
    ${DSL_GENERATED_DIR}/DSLRuleLexer.cpp
    ${DSL_GENERATED_DIR}/DSLRuleParser.cpp
)

add_custom_command(
    OUTPUT ${DSL_GENERATED_SRC}
        ${DSL_GENERATED_DIR}/DSLRuleLexer.h
        ${DSL_GENERATED_DIR}/DSLRuleParser.h
    COMMAND ${CMAKE_COMMAND} -E make_directory ${DSL_GENERATED_DIR}
    COMMAND ${Java_JAVA_EXECUTABLE} -jar ${ANTLR4_JAR}
        -Dlanguage=Cpp -package dsl -no-listener
        -o ${DSL_GENERATED_DIR}
        ${DSL_GRAMMAR}
    DEPENDS ${DSL_GRAMMAR}
    COMMENT "ANTLR4: generating C++ parser for DSLRule.g4"
    VERBATIM
)

add_custom_target(dsl_codegen DEPENDS ${DSL_GENERATED_SRC})

# Mark generated sources as GENERATED so CMake doesn't demand them upfront.
set_source_files_properties(${DSL_GENERATED_SRC} PROPERTIES GENERATED TRUE)

add_library(tuuli_dsl_compiler STATIC
    CDSLRuleCompiler.cpp CDSLRuleKinds.cpp CDSLBindingSignatures.cpp CDSLBindingTypes.cpp CDSLLegacySyntax.cpp
    ${DSL_GENERATED_SRC})
add_dependencies(tuuli_dsl_compiler dsl_codegen)
target_compile_features(tuuli_dsl_compiler PUBLIC cxx_std_17)
target_include_directories(tuuli_dsl_compiler PUBLIC ${CMAKE_CURRENT_SOURCE_DIR} ${DSL_GENERATED_DIR})
if(ANTLR4_INCLUDE)
    target_include_directories(tuuli_dsl_compiler SYSTEM PUBLIC ${ANTLR4_INCLUDE})
endif()
target_link_libraries(tuuli_dsl_compiler PUBLIC ${ANTLR4_LIB})

if(CMAKE_CURRENT_SOURCE_DIR STREQUAL CMAKE_SOURCE_DIR)
    include(CTest)
    if(BUILD_TESTING)
        add_executable(dsl_compiler_test test/RuleCompilerTest.cpp)
        target_link_libraries(dsl_compiler_test PRIVATE tuuli_dsl_compiler)
        add_test(NAME dsl_compiler_test COMMAND dsl_compiler_test)
    endif()
endif()

option(PG_ORCA_DSL_JNI "Build the shared rule frontend for RuleSolver" OFF)
if(PG_ORCA_DSL_JNI)
    # Only headers are needed. FindJNI before CMake 3.24 requires AWT even on headless JDKs.
    find_path(JNI_HEADERS jni.h HINTS "$ENV{JAVA_HOME}/include" REQUIRED)
    find_path(JNI_PLATFORM jni_md.h HINTS "${JNI_HEADERS}" PATH_SUFFIXES linux darwin win32 REQUIRED)
    add_library(tuuli_dsl_jni SHARED jni/RuleCompiler.cpp)
    set_target_properties(tuuli_dsl_jni PROPERTIES LIBRARY_OUTPUT_DIRECTORY "${CMAKE_BINARY_DIR}")
    target_include_directories(tuuli_dsl_jni PRIVATE ${JNI_HEADERS} ${JNI_PLATFORM})
    target_link_libraries(tuuli_dsl_jni PRIVATE tuuli_dsl_compiler)
    if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
        target_link_options(tuuli_dsl_jni PRIVATE "LINKER:-z,defs")
    endif()
endif()
