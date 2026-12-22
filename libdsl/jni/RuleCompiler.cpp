// Java owns the resulting symbols. No ORCA pointers or serialized IR cross JNI.
#include <jni.h>
#include <iterator>

#include "../CDSLRuleCompiler.h"

using namespace gpopt::dslparser;

// Transfer the overload table once per class loader. Symbol ordinals differ across runtimes.
extern "C" JNIEXPORT void JNICALL
Java_wtune_superopt_substitution_NativeRuleCompiler_signaturesV1(
	JNIEnv *env, jclass cls)
{
	auto accept = env->GetStaticMethodID(cls, "signature", "(Ljava/lang/String;[C)V");
	if (!accept) return;
	std::size_t count;
	const auto *table = gpopt::CDSLBindingSignatures::Signatures(count);
	for (std::size_t i = 0; i < count; ++i)
	{
		const auto &signature = table[i];
		auto name = env->NewStringUTF(signature.name);
		if (!name) return;
		const jsize size = signature.arity + 1;
		auto types = env->NewCharArray(size);
		if (!types) return;
		jchar kinds[std::size(gpopt::CDSLBindingSignatures::SBindingSignature{}.types)];
		for (jsize j = 0; j < size; ++j)
			kinds[j] = gpopt::CDSLOpSignature::WcSymPrefix(signature.types[j]);
		env->SetCharArrayRegion(types, 0, size, kinds);
		if (env->ExceptionCheck()) return;
		env->CallStaticVoidMethod(cls, accept, name, types);
		env->DeleteLocalRef(name);
		env->DeleteLocalRef(types);
		if (env->ExceptionCheck()) return;
	}
}

extern "C" JNIEXPORT jboolean JNICALL
Java_wtune_superopt_substitution_NativeRuleCompiler_lowerV2(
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
		auto clause = env->GetMethodID(cls, "binding", "(Z[C[Ljava/lang/String;)V");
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
			{
				jcharArray types = nullptr;
				if (!compiler.declaration_order.empty())
				{
					jchar kinds[std::size(gpopt::CDSLBindingSignatures::SBindingSignature{}.types)];
					if (args.size() >= std::size(kinds))
					{
						env->ThrowNew(error, "oversized binding signature");
						return false;
					}
					kinds[0] = gpopt::CDSLOpSignature::WcSymPrefix(compiler.TypeOf(name));
					for (size_t j = 0; j < args.size(); ++j)
						kinds[j + 1] = gpopt::CDSLOpSignature::WcSymPrefix(compiler.TypeOf(args[j]));
					types = env->NewCharArray(args.size() + 1);
					if (!types) return false;
					env->SetCharArrayRegion(types, 0, args.size() + 1, kinds);
					if (env->ExceptionCheck()) return false;
				}
				env->CallVoidMethod(receiver, method, static_cast<jboolean>(flag), types, fields);
				env->DeleteLocalRef(types);
			}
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
