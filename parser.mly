%{
open Exprs
open Types

let full_span() = (Parsing.symbol_start_pos (), Parsing.symbol_end_pos ())
let tok_span(start, endtok) = (Parsing.rhs_start_pos start, Parsing.rhs_end_pos endtok)

%}

%token <int64> NUM
%token <string> ID TYID VARIANT
%token DEF ANDDEF ADD1 SUB1 LPARENSPACE LPARENNOSPACE RPAREN LBRACK RBRACK LET IN EQUAL COMMA PLUS MINUS TIMES IF COLON ELSECOLON EOF PRINTSTACK TRUE FALSE ISBOOL ISNUM ISTUPLE EQEQ LESSSPACE LESS GREATER LESSEQ GREATEREQ AND OR NOT COLONEQ SEMI NIL LAMBDA BEGIN END SHADOW REC UNDERSCORE INT BOOL ARROW BAR TYPEDEFSTART OF MATCH WITH REF

%right SEMI
%left COLON COLONEQ
%left PLUS MINUS TIMES GREATER LESSSPACE GREATEREQ LESSEQ EQEQ AND OR
%left LPARENNOSPACE


%type <(Lexing.position * Lexing.position) Exprs.program> program

%start program

%%

const :
  | NUM { ENumber($1, full_span()) }
  | TRUE { EBool(true, full_span()) }
  | FALSE { EBool(false, full_span()) }
  | NIL %prec SEMI { ENil(full_span()) }

prim1 :
  | ADD1 { Add1 }
  | SUB1 { Sub1 }
  | NOT { Not }
  | ISBOOL { IsBool }
  | ISNUM { IsNum }
  | ISTUPLE { IsTuple }
  | PRINTSTACK { PrintStack }

bindings :
  | bind EQUAL expr { [($1, $3, full_span())] }
  | bind EQUAL expr COMMA bindings { ($1, $3, tok_span(1, 3))::$5 }

namebindings :
  | namebind EQUAL expr { [($1, $3, full_span())] }
  | namebind EQUAL expr COMMA namebindings { ($1, $3, tok_span(1, 3))::$5 }

match_branch :
| BAR VARIANT LPARENNOSPACE binds RPAREN ARROW expr { ($2, $4, $7) }
| BAR VARIANT LPARENSPACE binds RPAREN ARROW expr { ($2, $4, $7) }
| BAR VARIANT ARROW expr { ($2, [], $4) }


match_branches :
  | match_branch { [$1] }
  | match_branch match_branches { $1::$2 }

expr :
  | LET bindings IN expr { ELet($2, $4, full_span()) }
  | LET REC namebindings IN expr { ELetRec($3, $5, full_span()) }
  | IF expr COLON expr ELSECOLON expr { EIf($2, $4, $6, full_span()) }
  | MATCH expr WITH match_branches { EMatch ($2, $4, full_span())}

  | BEGIN expr END { $2 }
  | binop_expr SEMI expr { ESeq($1, $3, full_span()) }
  | binop_expr { $1 }

exprs :
  | expr { [$1] }
  | expr COMMA exprs { $1::$3 }

tuple_expr :
  | LPARENNOSPACE RPAREN { ETuple([], full_span()) }
  | LPARENSPACE RPAREN { ETuple([], full_span()) }
  | LPARENNOSPACE expr COMMA RPAREN { ETuple([$2], full_span()) }
  | LPARENSPACE expr COMMA RPAREN { ETuple([$2], full_span()) }
  | LPARENNOSPACE expr COMMA exprs RPAREN { ETuple($2::$4, full_span()) }
  | LPARENSPACE expr COMMA exprs RPAREN { ETuple($2::$4, full_span()) }

id :
  | ID %prec COLON { EId($1, full_span()) }


prim2 :
  | PLUS { Plus }
  | MINUS { Minus }
  | TIMES { Times }
  | AND { And }
  | OR { Or }
  | GREATER { Greater }
  | GREATEREQ { GreaterEq }
  | LESSSPACE { Less }
  | LESSEQ { LessEq }
  | EQEQ { Eq }

binop_expr :
  | binop_expr prim2 binop_operand %prec PLUS { EPrim2($2, $1, $3, full_span()) }
  | binop_operand COLONEQ binop_expr %prec COLONEQ {
      match $1 with
      | EGetItem(lhs, idx, _) -> ESetItem(lhs, idx, $3, full_span())
      | _ -> raise Parsing.Parse_error
    }
  | binop_operand %prec PLUS { $1 } 

binop_operand :
  // Primops
  | prim1 LPARENNOSPACE expr RPAREN { EPrim1($1, $3, full_span()) }
  // Tuples
  | tuple_expr { $1 }
  | binop_operand LBRACK expr RBRACK { EGetItem($1, $3, full_span()) }
  // Function calls
  | binop_operand LPARENNOSPACE exprs RPAREN %prec LPARENNOSPACE { EApp($1, $3, [], Unknown, full_span()) }
  | binop_operand LPARENNOSPACE RPAREN %prec LPARENNOSPACE { EApp($1, [], [], Unknown, full_span()) }
  | binop_operand LESS GREATER LPARENNOSPACE exprs RPAREN %prec LPARENNOSPACE { EApp($1, $5, [], Unknown, full_span()) }
  | binop_operand LESS GREATER LPARENNOSPACE RPAREN %prec LPARENNOSPACE { EApp($1, [], [], Unknown, full_span()) }
  | binop_operand LESS typ GREATER LPARENNOSPACE exprs RPAREN %prec LPARENNOSPACE { EApp($1, $6, [$3], Unknown, full_span()) }
  | binop_operand LESS typ GREATER LPARENNOSPACE RPAREN %prec LPARENNOSPACE { EApp($1, [], [$3], Unknown, full_span()) }
  | binop_operand LESS typ COMMA typs GREATER LPARENNOSPACE exprs RPAREN %prec LPARENNOSPACE { EApp($1, $8, $3::$5, Unknown, full_span()) }
  | binop_operand LESS typ COMMA typs GREATER LPARENNOSPACE RPAREN %prec LPARENNOSPACE { EApp($1, [], $3::$5, Unknown, full_span()) }
  // Parentheses
  | LPARENSPACE expr RPAREN { $2 }
  | LPARENNOSPACE expr RPAREN { $2 }
  // Lambdas
  | LPARENNOSPACE LAMBDA LPARENNOSPACE binds RPAREN ARROW typ COLON expr RPAREN { ELambda($4, $9, $7, full_span()) }
  | LPARENNOSPACE LAMBDA LPARENSPACE binds RPAREN ARROW typ COLON expr RPAREN { ELambda($4, $9, $7, full_span()) }
  | LPARENNOSPACE LAMBDA LPARENNOSPACE RPAREN ARROW typ COLON expr RPAREN { ELambda([], $8, $6, full_span()) }
  | LPARENNOSPACE LAMBDA LPARENSPACE RPAREN ARROW typ COLON expr RPAREN { ELambda([], $8, $6, full_span()) }
  | LPARENSPACE LAMBDA LPARENNOSPACE binds RPAREN ARROW typ COLON expr RPAREN { ELambda($4, $9, $7, full_span()) }
  | LPARENSPACE LAMBDA LPARENSPACE binds RPAREN ARROW typ COLON expr RPAREN { ELambda($4, $9, $7, full_span()) }
  | LPARENSPACE LAMBDA LPARENNOSPACE RPAREN ARROW typ COLON expr RPAREN { ELambda([], $8, $6, full_span()) }
  | LPARENSPACE LAMBDA LPARENSPACE RPAREN ARROW typ COLON expr RPAREN { ELambda([], $8, $6, full_span()) }
  // Union Constructors
  | VARIANT {EVariant($1, [], full_span())}
  | VARIANT LPARENNOSPACE exprs RPAREN { EVariant($1, $3, full_span()) }
  | VARIANT LPARENSPACE exprs RPAREN { EVariant($1, $3, full_span()) }
  // Simple cases
  | const { $1 }
  | id { $1 }

decl :
  | DEF ID LPARENNOSPACE RPAREN ARROW typ COLON expr { DFun($2, [], $8, $6, full_span()) }
  | DEF ID LPARENNOSPACE binds RPAREN ARROW typ COLON expr { DFun($2, $4, $9, $7, full_span()) }

binds :
  | bind { [$1] }
  | bind COMMA binds { $1::$3 }

bind :
  | namebind { $1 }
  | blankbind { $1 }
  | LPARENNOSPACE binds RPAREN { BTuple($2, full_span()) }
  | LPARENSPACE binds RPAREN { BTuple($2, full_span()) }

blankbind :
  | UNDERSCORE %prec SEMI { BBlank(full_span()) }

typ:
  | NIL { TyNil }
  | BOOL { TyBool }
  | INT { TyInt }
  | TYID { TyVar ($1) }
  | ID { TyName ($1) }
  | LPARENSPACE typ RPAREN { $2 }
  | LPARENNOSPACE typ RPAREN { $2 }
  | tuple_typ { $1 }
  | func_typ { $1 }


tuple_typs:
  | typ { [$1] }
  | typ TIMES tuple_typs { $1::$3 }

tuple_typ:
  | LPARENNOSPACE RPAREN { TyTup([]) }
  | LPARENSPACE RPAREN { TyTup([]) }
  | typ REF {TyTup([$1]) }
  | typ TIMES tuple_typs  { TyTup($1::$3) }

typs:
  | typ { [$1] }
  | typ COMMA typs { $1::$3 }

func_typ:
  | LBRACK RBRACK ARROW typ { TyArr([], $4) }
  | typ ARROW typ { TyArr([$1], $3) }
  | LBRACK typ RBRACK ARROW typ { TyArr([$2], $5) }
  | LBRACK typ COMMA typs RBRACK ARROW typ { TyArr($2::$4, $7)}
  
namebind :
  | ID %prec SEMI { BName ($1, TyBlank, full_span()) }
  | ID COLON typ %prec SEMI { BName($1, $3, full_span()) }
  | SHADOW ID %prec SEMI { BName($2, TyBlank, full_span()) }

declgroup :
  | decl { [$1] }
  | decl ANDDEF declgroup { $1::$3 }

decls :
  | { [] }
  | declgroup decls { $1::$2 }

def_variant :
  | VARIANT { ($1, TyTup([]), full_span()) }
  | VARIANT OF typ {($1, $3, full_span())}

def_variants:
  | def_variant { [$1] }
  | def_variant BAR def_variants { $1::$3 }
  | BAR def_variant BAR def_variants { $2::$4 }

typedef :
  | TYPEDEFSTART ID EQUAL def_variants {($2, $4, full_span())}

typedefinitions:
  | typedef { [$1] }
  | typedef ANDDEF typedefinitions { $1::$3 }

typedefgroup :
  | typedefinitions { UnionGroup($1) }

typedefs :
  | { [] }
  | typedefgroup typedefs { $1::$2 }

program :
  | typedefs decls expr EOF { Program($1, $2, $3, full_span()) }

%%
