/*
 * DSLRule.g4 — ANTLR4 grammar for the WeTune rewrite-rule DSL.
 *
 * Two operator trees followed by optional bindings and guards, e.g.
 *   Proj*<a1 s1>(Proj*<a0 s0>(Input<t0>))|Proj*<a1 s1>(Input<t0>)|AttrsSub(a1,s0)
 * CDSLRuleParser reads the typed contexts. CDSLRuleCompiler lowers implicit
 * references and constructors before CDSLRuleBindings checks their types
 * and dependencies. The selected dialect determines which forms are legal.
 *
 * Symbols always carry a numeric index (t0, a1, p0, s0, f0, n0) — WeTune never
 * emits a bare letter — so SYMBOL is [a-z][0-9]+, which cannot collide with the
 * capitalised operator/constraint identifiers matched by ID.
 */
grammar DSLRule;

// Generated C++ classes are emitted into the `dsl` namespace via the ANTLR
// `-package dsl` codegen flag (see libgpopt/src/dsl/CMakeLists.txt), keeping
// them out of gpopt's global scope. CDSLRuleParser.cpp uses dsl::DSLRuleParser.

// ---- parser rules ----------------------------------------------------------
// 'fragment' is a reserved word in ANTLR (fragment lexer rules), so the source
// and target trees are named 'frag'.
rule_       : frag BAR frag ( BAR constraints? )? EOF ;
frag        : op ;
op          : ID STAR? symlist? ( LP op ( COMMA op )* RP )? ;
symlist     : LT term+ GT ;
// Inline expressions lower to the same oriented bindings as the third segment.
// Constructor names/types are checked by the existing semantic builder.
term        : SYMBOL | ID LP ( term ( COMMA term )* )? RP ;
constraints : (constraint | binding) ( SEMI (constraint | binding) )* ;
constraint  : ID LP SYMBOL ( COMMA SYMBOL )* RP ;
binding     : pattern=call BIND output=SYMBOL
            | output=SYMBOL BIND (build=call | input=SYMBOL) ;
call        : ID LP ( SYMBOL ( COMMA SYMBOL )* )? RP ;

// ---- lexer rules -----------------------------------------------------------
BAR    : '|' ;
STAR   : '*' ;
LP     : '(' ;
RP     : ')' ;
LT     : '<' ;
GT     : '>' ;
COMMA  : ',' ;
SEMI   : ';' ;
BIND   : ':=' ;

// SYMBOL must precede ID; both are tried but ANTLR takes the longest match,
// and 't0' (len 2) beats 't' (len 1). Capitalised names ('Input') fail SYMBOL
// at char 0 and fall through to ID.
SYMBOL : [a-z] [0-9]+ ;
// Aggregate operators encode their function kind with an underscore
// (Agg_sum/Agg_average/Agg_count/Agg_max/Agg_min).
ID     : [A-Za-z] [A-Za-z_]* ;

WS     : [ \t\r\n]+ -> skip ;
