{-# LANGUAGE FlexibleInstances, OverloadedStrings, BangPatterns #-}
{-# LANGUAGE InstanceSigs #-}

{- HLINT ignore -}

module Language.Nano.TypeCheck where

import Language.Nano.Types
import Language.Nano.Parser

import qualified Data.List as L
import           Text.Printf (printf)  
import           Control.Exception (throw)

import Data.List (nub)

import Debug.Trace

--------------------------------------------------------------------------------
typeOfFile :: FilePath -> IO Type
typeOfFile f = parseFile f >>= typeOfExpr

typeOfString :: String -> IO Type
typeOfString s = typeOfExpr (parseString s)

typeOfExpr :: Expr -> IO Type
typeOfExpr e = do
  let (!st, t) = infer initInferState preludeTypes e
  if (length (stSub st)) < 0 then throw (Error ("count Negative: " ++ show (stCnt st)))
  else return t

--------------------------------------------------------------------------------
-- Problem 1: Warm-up
--------------------------------------------------------------------------------
{-
add_elem :: [a] -> a -> [a]
add_elem x y = if (elem y x) then
				x
				else
					y : x
-}

-- | Things that have free type variables
class HasTVars a where
  freeTVars :: a -> [TId]

-- | Type variables of a type
instance HasTVars Type where
  freeTVars :: Type -> [TId]
  freeTVars (TInt) = []
  freeTVars (TBool) = []
  --freeTVars (x :=> y) = nub ((freeTVars x) ++ (freeTVars y))
  freeTVars (x :=> y) = nub ((freeTVars x) ++ (freeTVars y)) --[(show x), (show y)]
  freeTVars (TVar x) = [x]
  freeTVars (TList x) = nub (freeTVars x)

-- | Free type variables of a poly-type (remove forall-bound vars)
instance HasTVars Poly where
  freeTVars :: Poly -> [TId]
  freeTVars (Mono x) = freeTVars x
  freeTVars (Forall x y) = filter (/= (x)) (freeTVars y)

-- | Free type variables of a type environment
instance HasTVars TypeEnv where
  freeTVars :: TypeEnv -> [TId]
  freeTVars gamma   = concat [freeTVars s | (x, s) <- gamma]  
  
-- | Look up a variable in a type environment
lookupVarType :: Id -> TypeEnv -> Poly
lookupVarType x ((y, s) : gamma)
  | x == y    = s
  | otherwise = lookupVarType x gamma
lookupVarType x [] = throw (Error ("unbound variable: " ++ x))

-- | Extend a type environment with a new binding
extendTypeEnv :: Id -> Poly -> TypeEnv -> TypeEnv
extendTypeEnv x s gamma = (x,s) : gamma  

-- | Look up a type variable in a substitution;
--   if not present, return the variable unchanged
lookupTVar :: TId -> Subst -> Type
{-
lookupTVar a sub = if (length sub > 0) then
						if fst (head sub) == a then
							snd (head sub)
							else
								lookupTVar a (tail sub)
								else
									TVar a
-}	



lookupTVar a sub = 
    -- We use trace here to print te current state of 'sub'
    -- Note: 'sub' must have a Show instance to use show
    -- trace ("Looking up in sub: " ++ show a ++ "\n") $
    if (length sub > 0) then
        if fst (head sub) == a then
            snd (head sub)
        else
            lookupTVar a (tail sub)
    else
        TVar a

							

-- | Remove a type variable from a substitution
removeTVar :: TId -> Subst -> Subst
removeTVar a sub = if (length sub > 0) then
						if fst (head sub) == a then
							tail sub
							else 
								(head sub) : (removeTVar a (tail sub))
								else
									sub
     
-- | Things to which type substitutions can be applied
--class Substitutable a where
  --apply :: Subst -> a -> a
  


-- | Apply substitution to type
{-
instance Substitutable Type where  
  
  apply sub (TVar a) =  recur_solution (TVar a) sub --(lookupTVar a sub)
                          where solution = lookupTVar a sub
                              is_variable :: Type -> Bool
                              is_variable (TVar _) = True
                              is_variable x = False
                              recur_solution :: Subst -> Type -> Type
                              recur_solution (TVar a) sub = if not (is_variable (lookupTVar a sub)) then
                                                        lookupTVar a sub
                                                        else if (lookupTVar a sub) == a then
                                                          a
                                                          else
                                                            recur_solution (lookupTVar a sub) sub
                                                        
  apply sub (a :=> b)         = (apply sub  (a)) :=> (apply sub (b))
  apply sub (TList a) = TList (apply sub a)
  apply sub x = x
-}

--instance Substitutable Type where 
  --apply :: Subst -> Type -> Type 
  {-
  apply sub (TVar a) = recur_solution (TVar a) sub
    where 
      is_variable (TVar _) = True
      is_variable _        = False

      recur_solution (TVar n) s

        | not (is_variable (lookupTVar n s)) = lookupTVar n s
        | lookupTVar n s == TVar n           = TVar n
        | otherwise                          = recur_solution (lookupTVar n s) s
      recur_solution x _ = x
  -}
  {-
  apply :: Subst -> Type -> Type
  apply sub (TVar a) = simplify_check (lookupTVar a sub) (TVar a)
  apply sub (a :=> b) = simplify_check (apply sub a :=> apply sub b) (a :=> b)
  apply sub (TList a) = simplify_check (TList (apply sub a)) (TList a)
  apply sub x         = x
    where
      simplify_check :: Type -> Type -> Type
      simplify_check x y = if x == y then
                            x
                            else
                              apply sub x
  -}
  {-
  apply :: Subst -> Type -> Type
  apply sub (TVar a)  = simplify_check (lookupTVar a sub) (TVar a)
  apply sub (a :=> b) = simplify_check (apply sub a :=> apply sub b) (a :=> b)
  apply sub (TList a) = simplify_check (TList (apply sub a)) (TList a)
  apply sub x         = x
    where
      simplify_check :: Type -> Type -> Type
      simplify_check x y = if x == y then x else apply sub x
  -}

--apply :: Subst -> Type -> Type
{-
apply sub (TVar a)  = simplify_check (lookupTVar a sub) (TVar a)
apply sub (a :=> b) = simplify_check (apply sub a :=> apply sub b) (a :=> b)
apply sub (TList a) = simplify_check (TList (apply sub a)) (TList a)
apply sub x         = x
  where
    simplify_check :: Type -> Type -> Type
    simplify_check x y = if x == y then x else apply sub x
-}
class Substitutable a where
  apply :: Subst -> a -> a

instance Substitutable Type where 
  apply sub (TVar a)  = simplify_check (lookupTVar a sub) (TVar a)
    where
      simplify_check x y = if x == y then x else apply sub x
  apply sub (a :=> b) = simplify_check (apply sub a :=> apply sub b) (a :=> b)
    where
      simplify_check x y = if x == y then x else apply sub x
  apply sub (TList a) = simplify_check (TList (apply sub a)) (TList a)
    where
      simplify_check x y = if x == y then x else apply sub x
  apply sub x         = x



-- | Apply substitution to poly-type
instance Substitutable Poly where    
  apply :: Subst -> Poly -> Poly
  apply sub (Mono a) = Mono (apply sub a)
  apply sub (Forall a b) = Forall a (apply (removeTVar a sub) b)

-- | Apply substitution to (all poly-types in) another substitution
instance Substitutable Subst where  
  apply :: Subst -> Subst -> Subst
  apply sub to = zip keys (map (apply sub) vals)
    where
      (keys, vals) = unzip to
      
-- | Apply substitution to a type environment
instance Substitutable TypeEnv where  
  apply :: Subst -> TypeEnv -> TypeEnv
  apply sub gamma = zip keys (map (apply sub) vals)
    where
      (keys, vals) = unzip gamma
      
-- | Extend substitution with a new type assignment
extendSubst :: Subst -> TId -> Type -> Subst
{-
extendSubst sub a t =     (new : replace) --trace ("Just added: " ++ (show (new)) ++ "\nThe inputs to extendSubst are " ++ (show a) ++ " and " ++ (show t) ++ "\n")
                        where replace :: Subst
                              --replace = map (apply [(a, t)] snd) sub --if (elem a (freeTVars (snd (head x)))) then
                              replace = map change sub
                              change :: (TId, Type) -> (TId, Type)
                              change x = (fst x, apply [(a, t)] (snd x)) 
                              new :: (TId, Type)
                              new = (a, apply sub t)          
-}

extendSubst sub a t = cleanse_duplicates    --(new : replace) --trace ("Just added: " ++ (show (new)) ++ "\nThe inputs to extendSubst are " ++ (show a) ++ " and " ++ (show t) ++ "\n")
                        where replace :: Subst
                              --replace = map (apply [(a, t)] snd) sub --if (elem a (freeTVars (snd (head x)))) then
                              replace = map change sub
                              change :: (TId, Type) -> (TId, Type)
                              change x = (fst x, apply [(a, t)] (snd x)) 
                              new :: (TId, Type)
                              new = (a, apply sub t) 
                              problem_list :: Subst
                              problem_list = filter (\(k, v) -> k == a) (new : replace)
                              cleanse_duplicates :: Subst
                              cleanse_duplicates  = if (length problem_list) == 1 then
                                                      (new : replace) --trace ("no duplicates detected, length of problem_list is " ++ (show problem_list) ++ "\nThis is full list: " ++ (show (new : replace)) ++ "\nThis is what I am searching for " ++ (show a) ++ "\n")
                                                      else 
                                                        (unify1 (new : replace) (snd (head problem_list)) (snd (head (tail problem_list)))) --trace ("Duplicates of " ++ (show a) ++ " detected.\n")
--------------------------------------------------------------------------------
-- Problem 2: Unification
--------------------------------------------------------------------------------
      
-- | State of the type inference algorithm
{-    
data InferState = InferState { 
    stSub :: Subst -- ^ current substitution
  , stCnt :: Int   -- ^ number of fresh type variables generated so far
} deriving (Eq,Show)
-}

data InferState = InferState { 
    stSub :: Subst 
  , stCnt :: Int   
} deriving (Eq, Show)




-- | Initial state: empty substitution; 0 type variables
initInferState = InferState [] 0

-- | Fresh type variable number n
freshTV n = TVar ("a" ++ show n)
    
-- | Extend the current substitution of a state with a new type assignment   
extendState :: InferState -> TId -> Type -> InferState
extendState (InferState sub n) a t = InferState (extendSubst sub a t) n
        
-- | Unify a type variable with a type; 
--   if successful return an updated state, otherwise throw an error
unifyTVar :: InferState -> TId -> Type -> InferState
unifyTVar x a b =   (InferState { stSub = unifyTVar1 (stSub x) a b, stCnt = stCnt x })

unifyTVar1 :: Subst -> TId -> Type -> Subst
unifyTVar1 st a (TVar b) | a == b =    st --unifyTVar st a (TVar a) = st    trace ("unifyTVar1 called with: " ++ show a ++ " and " ++ show b ++ "\n")
{-
unifyTVar1 st a b = if (elem a (freeTVars b)) then
                      throw (Error ("type error 1 " ++ (show a) ++ " " ++ (show b)))
                      else
                        extendSubst st a b
-}
unifyTVar1 st a b = 
  --trace ("unifyTVar1 called with: " ++ show a ++ " and " ++ show b ++ "\n") $
  if (elem a (freeTVars b)) then
    throw (Error ("type error 1 " ++ (show a) ++ " " ++ (show b)))
  else
    extendSubst st a b
-- | Unify two types;
--   if successful return an updated state, otherwise throw an error

get_type :: Type -> String
get_type (TInt) = "a"
get_type (TBool) = "b"
get_type (_ :=> _) = "f"
get_type (TVar _) = "v"
get_type (TList _) = "l"

unify :: InferState -> Type -> Type -> InferState

unify a b c = InferState { stSub =  nub (unify1 (stSub a) b c), stCnt = stCnt a }
{-
  problem_list :: Subst
                              problem_list = filter (\(k, v) -> k == a) replace
                              cleanse_duplicates :: Subst -> Subst -> Subst
                              cleanse_duplicates x y = if (length x) == 0 then
                                y
                                else 
-}

unify1 :: Subst -> Type -> Type -> Subst

unify1 st (TVar a) b = unifyTVar1 st a b
unify1 st a (TVar b) = unifyTVar1 st b a

--remove_duplicate :: Subst -> Subst


{-
unify st  a b = if (get_type a) /= (get_type b)  then
                  throw (Error "type error")
                  else
                    nub ()
-}

--unify1 st (a :=> b) (c :=> d) = (nub ((unify1 st a c) ++ (unify1 st b d))) --trace ("\nshow a: " ++ (show a) ++ " show b: " ++ (show b) ++ " show c: " ++ (show c) ++ " show d: " ++ (show d) ++ "\n")
unify1 st (a :=> b) (c :=> d) = unify1 (unify1 st a c) b d
unify1 st (TList a) (TList b) = unify1 st a b
unify1 st TBool TBool = st
unify1 st TInt TInt = st
unify1 st a b =  throw (Error ("type error 2 " ++ (show a) ++ " " ++ (show b)))


--------------------------------------------------------------------------------
-- Problem 3: Type Inference
--------------------------------------------------------------------------------    



  
infer :: InferState -> TypeEnv -> Expr -> (InferState, Type)
infer st _   (EInt _)          = (st, TInt)
infer st _   (EBool _)         = (st, TBool)
infer st gamma (EVar x)        =  ( InferState { stSub = stSub st, stCnt = fst (helper (lookupVarType x gamma))}, snd (helper (lookupVarType x gamma))) --trace ("here in var: " ++ (show ( helper (lookupVarType x gamma))) ++ "\nbefore helper: " ++ (show (lookupVarType x gamma)) ++ "\n" ++ "var value: " ++ (show x) ++ "\nsubsitution used: " ++ (show (stSub st)) ++ "\n type environment: " ++ (show gamma)  ++ "\n") 
 --(new_st, helper (lookupVarType x gamma)) --
  where helper :: Poly -> (Int, Type)
        helper (Mono a) = (stCnt st, a)
        helper (a) =  (instantiate ((stCnt st) + 3) (a))
        --new_st :: InferState
        --new_st = fst (instantiate ((stCnt st) + 1) (a))
infer st gamma (ELam x body)   =   (body_type, applied_type :=> body_type1) --trace ("type of body : " ++  "\n") --trace ("here")
  where   
    new_var ::  TId
    new_var =   ("a" ++ (show ((stCnt st) + 1))) --trace ("here at lambda\n")
    new_infer_state :: InferState
    new_infer_state = InferState { stSub = stSub st, stCnt = ((stCnt st) + 1) }
    new_type_env :: TypeEnv
    new_type_env =  (extendTypeEnv x (Mono (TVar new_var)) gamma) --trace ("\n" ++ (show x) ++ " now set to type " ++ (show ((Mono (TVar new_var))))++ "\n") trace ("\nx: " ++ (show x) ++ " body: " ++ (show body) ++ " new_var " ++ (show new_var) ++ "\n")
    body_type :: InferState
    body_type =   (fst (infer new_infer_state new_type_env body)) --trace ("new var: " ++ new_var ++ "\nx: " ++ x ++ "\n new_type_env: " ++ (show new_type_env) ++ "\n")
    body_type1 =   (snd (infer new_infer_state new_type_env body)) -- trace ("expression body: " ++ (show body) ++ "\n")
    applied_type :: Type
    applied_type =    (apply (stSub body_type) (TVar new_var)) --trace ("applied_type lambda: " ++ (show (stSub body_type)) ++ "body type: " ++ "\n") trace ("lambda subsitution: var: " ++ (show new_var) ++ "\nsubsitution list: " ++ (show (stSub body_type)))
infer st gamma (EApp e1 e2)    =   (unity, final_sub) --trace ("EApp actual expression value: " ++ (show (EApp e1 e2)) ++ "\n")
  where e1_infer =    (infer st gamma e1) -- trace ("here at app\n")
        e2_infer =    (infer (fst e1_infer) gamma e2) -- trace ("e1_infer : " ++ (show (snd e1_infer)) ++ "\n") trace ("e1_infer : " ++ (show (snd e1_infer)) ++ "\nthis is e1 expression: " ++ (show e1) ++ "\n")
        result_type :: Type
        result_type =  (TVar ("a" ++ show ((stCnt (fst e2_infer)) + 1))) -- plus 1 trace ("result_type count: " ++ (show ((stCnt (fst e2_infer)) + 1)) ++ "\n") trace ("here bench " ++ (show e2) ++ "\n")
        new_infer_state :: InferState
        new_infer_state = InferState { stSub = stSub (fst e2_infer), stCnt = ((stCnt (fst e2_infer)) + 1) } --plus 1
        e1_type :: Type
        e1_type =   ((snd (e2_infer)) :=> result_type) --trace ("snd e2_infer: " ++ (show (snd (e2_infer))) ++ "\n")
        unity :: InferState
        unity =     (unify new_infer_state e1_type (snd (e1_infer)) ) --(unify new_infer_state (snd (e1_infer)) e1_type)   trace ("e1_infer: " ++ (show (snd (e1_infer))) ++ " e1_type: " ++ (show e1_type) ++ "\n")   trace ("about to unify " ++ (show e1_type) ++ " and e1_infer " ++ (show (snd (e1_infer))) ++ "\nhere is e1: " ++ (show e1) ++ "\nhere is subsitution: " ++ (show (stSub new_infer_state)) ++ "\nhere is type environment: " ++ (show gamma) ++ "\n") trace ("about to unify " ++ (show e1_type) ++ " and " ++ (show (snd (e1_infer))) ++ "\nHere is the full expression: " ++ (show (EApp e1 e2)) ++ "\n")
        final_sub :: Type
        final_sub =   (apply (stSub unity) (result_type) ) -- trace ("result type: " ++ (show result_type) ++ "\n" ++ "subsitution: " ++ (show (stSub unity)) ++ "\n")
{-
infer st gamma (ELet x e1 e2)  = infer (InferState { stSub = (stSub (fst e1_infer)), stCnt = stCnt (fst e1_infer) }) extend e2
  where e1_infer =    (infer st gamma e1) --trace ("ELet e1: " ++ (show e1) ++ "\n") trace ("ELet e1: " ++ (show e1) ++ "\n")
        generalized =   (generalize gamma (snd e1_infer)) --trace ("ELet e1: " ++ (show e1)  ++ " ELet e1_infer: " ++ (show (snd e1_infer)) ++ "\n")
        extend =  (extendTypeEnv x (generalized) gamma) --Mono (snd e1_infer)   trace ("ELet generalized: " ++ (show generalized) ++ "\n" ++ "new type env 1: " ++ (show (extendTypeEnv x (generalized) gamma) ) ++ "\n" ++ "ELet x value: " ++ (show x) ++ "\n")
-}

infer st gamma (ELet x e1 e2)  = infer (InferState { stSub = (final_sub), stCnt = stCnt (fst e1_infer) }) extend e2
  where new_e1_value :: Type
        new_e1_value = (TVar ("a" ++ show ((stCnt (st)) + 1)))
        new_e1_inferstate :: InferState
        new_e1_inferstate = InferState { stSub = stSub st, stCnt = (stCnt st) + 1 }
        new_type_env = extendTypeEnv x (Mono (new_e1_value)) gamma
        e1_infer =   trace ("this is new_type_env: " ++ (show new_type_env) ++ "\n") (infer new_e1_inferstate new_type_env e1) --trace ("ELet e1: " ++ (show e1) ++ "\n") trace ("ELet e1: " ++ (show e1) ++ "\n")
        final_sub :: Subst
        final_sub = stSub (unify (fst e1_infer) new_e1_value (snd (e1_infer)))
        generalized = trace ("This is e1_infer: " ++ (show e1_infer) ++ "\n")  (generalize new_type_env (snd e1_infer)) --trace ("ELet e1: " ++ (show e1)  ++ " ELet e1_infer: " ++ (show (snd e1_infer)) ++ "\n")
        extend =  (extendTypeEnv x (generalized) new_type_env) --Mono (snd e1_infer)   trace ("ELet generalized: " ++ (show generalized) ++ "\n" ++ "new type env 1: " ++ (show (extendTypeEnv x (generalized) gamma) ) ++ "\n" ++ "ELet x value: " ++ (show x) ++ "\n")
        
infer st gamma (EBin op e1 e2) =  (infer st gamma asApp)
  where
    asApp = EApp (EApp opVar e1) e2
    opVar = EVar (show op)
infer st gamma (EIf c e1 e2) = infer st gamma asApp
  where
    asApp = EApp (EApp (EApp ifVar c) e1) e2
    ifVar = EVar "if"    
infer st gamma ENil = infer st gamma (EVar "[]")

tuple_search :: Poly -> TypeEnv -> Bool
tuple_search _ [] = False
tuple_search x y = if (snd (head y)) == x then
                      True
                      else
                        tuple_search x (tail y)

closedTVars :: Type -> TypeEnv -> [Id]
closedTVars (TInt) a = []
closedTVars (TBool) a = []
  --freeTVars (x :=> y) = nub ((freeTVars x) ++ (freeTVars y))
closedTVars (x :=> y) a = nub ((closedTVars x a) ++ (closedTVars y a)) --[(show x), (show y)]
closedTVars (TVar x) a = if ((tuple_search (Mono (TVar x)) a)  ==  True) then
                            []
                            else
                              [x]
closedTVars (TList x) a = nub (closedTVars x a)

forall1 :: [Id] -> Type -> Poly
forall1 [] y = Mono y
forall1 x y = (Forall (head x) (forall1 (tail x) y))

-- | Generalize type variables inside a type
generalize :: TypeEnv -> Type -> Poly
generalize gamma t =  helper gamma t gamma
                        where helper :: TypeEnv -> Type -> TypeEnv -> Poly
                              helper [] t start = forall1 (closedTVars t start) t
                              helper gamma t start = if (snd (head gamma)) == (Mono t) then
                                                        Mono t
                                                        else
                                                          helper (tail gamma) t start
    
-- | Instantiate a polymorphic type into a mono-type with fresh type variables
instantiate :: Int -> Poly -> (Int, Type)
instantiate n s = helper n [] s
  where
    helper :: Int -> Subst -> Poly -> (Int, Type)
    helper n sub (Mono t)     = (n, apply sub t)
    helper n sub (Forall a s) = helper (n + 1) ((a, freshTV n):sub) s
      
-- | Types of built-in operators and functions      
preludeTypes :: TypeEnv
preludeTypes =
  [ ("+",    Mono (TInt :=> TInt :=> TInt))
  , ("-",    Mono (TInt :=> TInt :=> TInt))
  , ("*",    Mono (TInt :=> TInt :=> TInt))
  , ("/",    Mono (TInt :=> TInt :=> TInt))
  , ("==",   Forall "b" (Mono ((TVar "b") :=> (TVar "b") :=> TBool)))
  , ("!=",   Forall "b" (Mono ((TVar "b") :=> (TVar "b") :=> TBool)))
  , ("<",    Mono (TInt :=> TInt :=> TInt))
  , ("<=",   Mono (TInt :=> TInt :=> TInt))
  , ("&&",    Mono (TBool :=> TBool :=> TBool))
  , ("||",   Mono (TBool :=> TBool :=> TBool))
  , ("if",    (Forall "c" (Mono (TBool :=> (TVar "c") :=> (TVar "c") :=> (TVar "c")))))
  -- lists: 
  , ("[]",   Forall "b" (Mono (TList (TVar "b"))))
  , (":",    Forall "b" (Mono ((TVar "b") :=> (TList (TVar "b")) :=> (TList (TVar "b")))))
  , ("head", Forall "b" (Mono ((TList (TVar "b")) :=> (TVar "b"))))
  , ("tail", Forall "b" (Mono ((TList (TVar "b")) :=> (TList (TVar "b")))))
  ]
