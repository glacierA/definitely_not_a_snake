open Printf
open Exprs
open Pretty
open Types

(* TODO: Define any additional exceptions you want *)
exception ParseError of string (* parse-error message *)

exception UnboundId of string * sourcespan (* name, where used *)

exception UnboundFun of string * sourcespan (* name of fun, where used *)

exception ShadowId of string * sourcespan * sourcespan (* name, where used, where defined *)

exception DuplicateId of string * sourcespan * sourcespan (* name, where used, where defined *)

exception DuplicateFun of string * sourcespan * sourcespan (* name, where used, where defined *)

exception Overflow of int64 * sourcespan (* value, where used *)

exception Arity of int * int * sourcespan (* intended arity, actual arity, where called *)

exception NotYetImplemented of string (* TODO: Message to show *)

exception Unsupported of string * sourcespan

exception InternalCompilerError of string (* Major failure: message to show *)

exception LetRecNonFunction of sourcespan bind * sourcespan (* name binding, where defined *)

exception ShouldBeFunction of string * sourcespan (* name, where defined *)

exception
  TypeError of
    typ * sourcespan expr (* expected type, but some kind of error in the expression, at location *)

exception TypeMismatchError of typ * sourcespan expr * typ

exception
  DeclArity of string * int * int * sourcespan (* name, num args, num types, where defined *)

exception
  TupleDestructureMismatchError of
    sourcespan expr * int * sourcespan (*Expression, number of arg sit actually has*)

exception
  AppArityMismatchError of
    sourcespan expr * int * int * sourcespan (*Function, expected args, applied args *)

exception AccessNotTuple of sourcespan expr

exception GetTooLow of sourcespan expr * int * int

exception GetTooHigh of sourcespan expr * int * int

let known_compiletime_exn exn =
  match exn with
  | ParseError _
   |NotYetImplemented _
   |InternalCompilerError _
   |UnboundId _
   |UnboundFun _
   |ShadowId _
   |DuplicateId _
   |DuplicateFun _
   |Overflow _
   |DeclArity _
   |ShouldBeFunction _
   |LetRecNonFunction _
   |Unsupported _
   |TypeError _
   |AppArityMismatchError _
   |TupleDestructureMismatchError _
   |TypeMismatchError _
   |AccessNotTuple _
   |GetTooLow _
   |GetTooHigh _
   |Arity _ -> true
  | _ -> false
;;

let print_error exn =
  match exn with
  | ParseError msg -> msg
  | NotYetImplemented msg -> "Not yet implemented: " ^ msg
  | Unsupported (msg, loc) -> sprintf "Unsupported: %s at <%s>" msg (string_of_sourcespan loc)
  | InternalCompilerError msg -> "Internal Compiler Error: " ^ msg
  | UnboundId (x, loc) ->
      sprintf "The identifier %s, used at <%s>, is not in scope" x (string_of_sourcespan loc)
  | UnboundFun (x, loc) ->
      sprintf "The function name %s, used at <%s>, is not in scope" x (string_of_sourcespan loc)
  | ShadowId (x, loc, existing) ->
      sprintf "The identifier %s, defined at <%s>, shadows one defined at <%s>" x
        (string_of_sourcespan loc) (string_of_sourcespan existing)
  | DuplicateId (x, loc, existing) ->
      sprintf "The identifier %s, redefined at <%s>, duplicates one at <%s>" x
        (string_of_sourcespan loc) (string_of_sourcespan existing)
  | DuplicateFun (x, loc, existing) ->
      sprintf "The function name %s, redefined at <%s>, duplicates one at <%s>" x
        (string_of_sourcespan loc) (string_of_sourcespan existing)
  | Overflow (num, loc) ->
      sprintf "The number literal %Ld, used at <%s>, is not supported in this language" num
        (string_of_sourcespan loc)
  | Arity (expected, actual, loc) ->
      sprintf "The function called at <%s> expected an arity of %d, but received %d arguments"
        (string_of_sourcespan loc) expected actual
  | DeclArity (name, num_args, num_types, loc) ->
      sprintf "The function %s, defined at %s, has %d arguments but only %d types provided" name
        (string_of_sourcespan loc) num_args num_types
  | AppArityMismatchError (func, expected, given, loc) ->
      sprintf "The function %s, defined at %s, expects %d arguments but was given %d"
        (string_of_expr func) (string_of_sourcespan loc) expected given
  | TupleDestructureMismatchError (tup, expected, loc) ->
      sprintf "The tuple %s at %s, has %d elements" (string_of_expr tup) (string_of_sourcespan loc)
        expected
  | AccessNotTuple expr ->
      let source = get_tag_E expr in
      sprintf "Expected an expression of type tuple at %s but got %s" (string_of_sourcespan source)
        (string_of_expr expr)
  | TypeMismatchError (expected, expr, given) ->
      let source = get_tag_E expr in
      sprintf "Expected value of type %s at %s but got %s of type %s" (string_of_type expected)
        (string_of_sourcespan source) (string_of_expr expr) (string_of_type given)
  | GetTooLow (expr, tuple_size, given) ->
      let source = get_tag_E expr in
      sprintf "The index %d is too low for the tuple %s, at %s, with %d elements" given
        (string_of_expr expr) (string_of_sourcespan source) tuple_size
  | GetTooHigh (expr, tuple_size, given) ->
      let source = get_tag_E expr in
      sprintf "The index %d is too high for the tuple %s, at %s, with %d elements" given
        (string_of_expr expr) (string_of_sourcespan source) tuple_size
  | ShouldBeFunction (name, loc) ->
      sprintf "The function %s, at %s, should be function" name (string_of_sourcespan loc)
  | LetRecNonFunction (bind, loc) ->
      sprintf "Binding error at %s: Let-rec expected a name binding to a lambda; got %s"
        (string_of_sourcespan loc) (string_of_bind bind)
  | TypeError (typ, expr) ->
      sprintf "The type %s was expected for the expression: %s" (string_of_type typ)
        (string_of_expr expr)
  | _ -> sprintf "%s" (Printexc.to_string exn)
;;

(* Stringifies a list of compilation errors *)
let print_errors (exns : exn list) : string list = List.map print_error exns
