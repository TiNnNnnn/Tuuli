// Java owns the resulting symbols. No ORCA pointers or serialized IR cross JNI.
#include <jni.h>

#include "libgpopt/src/dsl/compile/CDSLRuleCompiler.h"

using namespace gpopt::dslparser;

extern "C" JNIEXPORT jboolean JNICALL
Java_wtune_superopt_substitution_NativeRuleCompiler_lowerV1(
	JNIEnv *env, jobject receiver, jstring text, jboolean single)
{
	auto error = env->FindClass("java/lang/IllegalArgumentException");
	if (!error) return false;
	const char *chars = env->GetStringUTFChars(text, nullptr);
	if (!chars) return false;
	try
	{
		std::string input(chars);
		env->ReleaseStringUTFChars(text, chars);
		chars = nullptr;
		CDSLRuleCompiler compiler(gpopt::EDslSyntax::Compat,
			single ? ECompilerInput::ProofTemplate : ECompilerInput::ProofRule);
		if (!compiler.Compile(input))
		{
			env->ThrowNew(error, compiler.err.c_str());
			return false;
		}
		auto strings = env->FindClass("java/lang/String");
		if (!strings) return false;
		auto cls = env->GetObjectClass(receiver);
		if (!cls) return false;
		auto op = env->GetMethodID(cls, "operator", "(ZI[Ljava/lang/String;)V");
		if (!op) return false;
		auto clause = env->GetMethodID(cls, "binding", "(Z[Ljava/lang/String;)V");
		if (!clause) return false;
		auto premise = env->GetMethodID(cls, "premise", "([Ljava/lang/String;)V");
		if (!premise) return false;
		// Keep the number of live JNI references independent of rule size.
		auto emit = [&](jmethodID method, bool flag, const std::string &name,
						const std::vector<std::string> &args, const std::string *ctor = nullptr,
						jint arity = 0) {
			auto fields = env->NewObjectArray(args.size() + (ctor ? 2 : 1), strings, nullptr);
			if (!fields) return false;
			jsize i = 0;
			auto put = [&](const std::string &s) {
				auto value = env->NewStringUTF(s.c_str());
				if (!value) return false;
				env->SetObjectArrayElement(fields, i++, value);
				env->DeleteLocalRef(value);
				return !env->ExceptionCheck();
			};
			if (!put(name) || (ctor && !put(*ctor))) return false;
			for (const auto &arg : args)
				if (!put(arg)) return false;
			if (method == op)
				env->CallVoidMethod(receiver, method, static_cast<jboolean>(flag), arity, fields);
			else if (method == premise)
				env->CallVoidMethod(receiver, method, fields);
			else
				env->CallVoidMethod(receiver, method, static_cast<jboolean>(flag), fields);
			env->DeleteLocalRef(fields);
			return !env->ExceptionCheck();
		};
		auto visit = [&](auto &self, bool source, const SOperator &node) -> bool {
			if (!emit(op, source, node.token, node.slots, nullptr, node.children.size())) return false;
			for (const auto &child : node.children)
				if (!self(self, source, child)) return false;
			return true;
		};
		if (!visit(visit, true, compiler.source) || (!single && !visit(visit, false, compiler.target)))
			return false;
		for (const auto &b : compiler.bindings)
			if (!emit(clause, b.match, b.output, b.operands, &b.constructor)) return false;
		for (const auto &p : compiler.premises)
			if (!emit(premise, false, p.name, p.symbols)) return false;
		return compiler.inferred_schema;
	}
	catch (const std::exception &e)
	{
		if (chars) env->ReleaseStringUTFChars(text, chars);
		env->ThrowNew(error, e.what());
	}
	catch (...)
	{
		if (chars) env->ReleaseStringUTFChars(text, chars);
		env->ThrowNew(error, "native DSL compilation failed");
	}
	return false;
}
