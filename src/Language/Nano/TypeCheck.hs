{-# LANGUAGE FlexibleInstances, OverloadedStrings, BangPatterns #-}
{-# LANGUAGE InstanceSigs #-}

module Language.Nano.TypeCheck where

import Language.Nano.Types
import Language.Nano.Parser

-- import qualified Data.List as L
-- import           Text.Printf (printf)  
-- import           Control.Exception (throw)

--------------------------------------------------------------------------------
-- For printing the resulting type of an expression
--------------------------------------------------------------------------------

-- The initial type environment is empty
initTypeEnv :: TypeEnv
initTypeEnv = preludeTypes

typeOfFile :: FilePath -> IO TypeOrError
typeOfFile f = parseFile f >>= typeOfExpr

typeOfString :: String -> IO TypeOrError
typeOfString s = typeOfExpr (parseString s)

typeOfExpr :: Expr -> IO TypeOrError
typeOfExpr e = return (typeCheck initTypeEnv e)


--------------------------------------------------------------------------------
-- Helper Functions for manipulating types/type environments
--------------------------------------------------------------------------------
  
-- | Look up a variable in a type environment
lookupVarType :: Id -> TypeEnv -> TypeOrError
lookupVarType x ((y, t) : gamma)
  | x == y    = Ok t
  | otherwise = lookupVarType x gamma
lookupVarType x [] = Error ("unbound variable: " ++ x)

-- | Extend a type environment with a new binding
extendTypeEnv :: Id -> Type -> TypeEnv -> TypeEnv
extendTypeEnv x s gamma = (x,s) : gamma  

--------------------------------------------------------------------------------
-- TODO: the type checker
--------------------------------------------------------------------------------

-- the function you are implementing
typeCheck :: TypeEnv -> Expr -> TypeOrError
typeCheck _ (EInt _) = Ok TInt
typeCheck _ (EBool _) = Ok TBool
typeCheck _ ENil = Ok TIntList
typeCheck tenv (EVar x) = lookupVarType x tenv
typeCheck tenv (EIf c t e) =
  case typeCheck tenv c of
    Error m -> Error m
    Ok t1 ->
      case typeCheck tenv t of
        Error m -> Error m
        Ok t2 ->
          case typeCheck tenv e of
            Error m -> Error m
            Ok t3 -> if (t1 == TBool && t2 == t3)
                      then Ok t3
                      else Error "type error"
typeCheck tenv (ELam x t body) =
  let tenv2 = extendTypeEnv x t tenv
  in case typeCheck tenv2 body of
    Error m -> Error m
    Ok tBody -> Ok (TFun t tBody)
typeCheck tenv (EApp f arg) =
  case typeCheck tenv f of
    Error m -> Error m
    Ok (TFun tIn tOut) ->
      case typeCheck tenv arg of
        Error m -> Error m
        Ok tArg -> if tArg == tIn then Ok tOut else Error "type error"
    Ok _ -> Error "type error"
typeCheck tenv (ELet x t e1 e2) =
  let tenv2 = extendTypeEnv x t tenv
  in case typeCheck tenv2 e1 of
    Error m -> Error m
    Ok t1 -> if t1 == t
              then typeCheck tenv2 e2
              else Error "type error"
typeCheck tenv (EBin op e1 e2) =
  case typeCheck tenv e1 of
    Error m -> Error m
    Ok t1 ->
      case typeCheck tenv e2 of
        Error m -> Error m
        Ok t2 -> binopType op t1 t2

binopType :: Binop -> Type -> Type -> TypeOrError
binopType Plus TInt TInt        = Ok TInt
binopType Minus TInt TInt       = Ok TInt
binopType Mul TInt TInt         = Ok TInt
binopType Lt TInt TInt          = Ok TBool
binopType Le TInt TInt          = Ok TBool
binopType Eq TInt TInt          = Ok TBool
binopType Eq TBool TBool        = Ok TBool
binopType Eq TIntList TIntList  = Ok TBool
binopType Ne TInt TInt          = Ok TBool
binopType Ne TBool TBool        = Ok TBool
binopType Ne TIntList TIntList  = Ok TBool
binopType And TBool TBool       = Ok TBool
binopType Or TBool TBool        = Ok TBool
binopType Cons TInt TIntList    = Ok TIntList
binopType _ _ _                 = Error "type error"

-- | Types of built-in operators and functions.
--   The parser turns  e1 + e2  into  EApp (EApp (EVar "+") e1) e2.

preludeTypes :: TypeEnv
preludeTypes =
  [ (":",    TFun TInt (TFun TIntList TIntList))
  , ("head", TFun TIntList TInt)
  , ("tail", TFun TIntList TIntList)
  , ("null", TFun TIntList TBool)
  ]