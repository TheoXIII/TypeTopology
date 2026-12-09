Theo Hepburn, started 9 December 2026

We define a simple Lambda calculus-like language with natural numbers and lists
of natural numbers as the available basic types.

This language is based on an example language created by Francesco Mazzoli
(https://web.archive.org/web/20241226000705/https://mazzo.li/posts/Lambda.html)

\begin{code}

{-# OPTIONS --safe --without-K #-}

module gist.Complexity.Language where

open import MLTT.Spartan hiding (_∙_)
open import Naturals.Properties renaming (pred to pred')
open import MLTT.Vector renaming (Vector to Vec)
open import MLTT.Fin hiding (pred)
open import MLTT.List

\end{code}

Our language features natural numbers and lists of natural numbers as the only
basic types. It is possible to construct functions on top of this type.

\begin{code}

infixr 30 _⇒_
data LType : 𝓤₀ ̇  where
 nat : LType
 list : LType
 _⇒_ : LType → LType → LType

\end{code}

`Ctx` is a vector of types in our language. It will be used to store the types
of the variables in scope for a term.

The type of the variable with de Bruijn index i is stored at position i of `Ctx`.

\begin{code}

Ctx : ℕ → 𝓤₀ ̇
Ctx = Vec LType

\end{code}

The syntax of terms in our language is defined as follows using an inductive
family of datatypes.

`zero`, `suc` and `pred` are the constructors for natural numbers.
`zero` is the base case. `suc` and `pred` take a natural number and return
another natural number.

`nil` and `cons` are the constructors for lists. `nil` is the base case and
`cons` takes a list and returns another `list`.

`var` is a variable lookup. We identify variables using their de Bruijn index i,
rather than using a naming system.

`if_then_else_` allows for conditional branching depending on the value of a
natural number, since we don't have boolean types in our language. It takes
3 explicit arguments: a natural number and 2 further arguments of the same type
σ, and returns a term of type σ.

`_∙_` is the application operator, allowing a function to be applied to an
argument. It takes 2 arguments: the first of function type σ → τ, and the
second of type σ; and returns a term of type τ.

`nrec` allows for recursion on natural numbers. It takes 3 arguments:
a natural number, a term of type σ, and a function term of type σ → σ; and
returns a type of term σ.

We will define the semantics so that at each step of the recursion, the function
will be applied to the result of the previous recursion.

`lrec` allows for recursion on lists. This will be the only way to read the
contents of a list. It takes 3 arguments: a list, a term of type σ, and a
function term of type σ → nat → σ; and returns a term of type σ.

We will define the semantics so that at each step of the recursion, the function
will be applied to the result of the previous recursion as the first argument,
and the element of the list corresponding to the current recursion step as the
second.

\begin{code}

infixl 20 _∙_
data Term {n : ℕ} (Γ : Ctx n) : LType → 𝓤₀ ̇  where
 var : (v : Fin n) → Term Γ (Γ !! v)
 zero : Term Γ nat
 suc : Term Γ nat → Term Γ nat
 pred : Term Γ nat → Term Γ nat
 nil : Term Γ list
 cons : Term Γ nat → Term Γ list → Term Γ list
 if_then_else_ : {σ : LType} → Term Γ nat → Term Γ σ → Term Γ σ → Term Γ σ
 _∙_ : {σ τ : LType} → Term Γ (σ ⇒ τ) → Term Γ σ → Term Γ τ
 lam : (σ : LType) {τ : LType} → Term (σ ∷ Γ) τ → Term Γ (σ ⇒ τ)
 nrec : {σ : LType} → Term Γ nat → Term Γ σ → Term Γ (σ ⇒ σ) → Term Γ σ
 lrec : {σ : LType} → Term Γ list → Term Γ σ → Term Γ (σ ⇒ nat ⇒ σ) → Term Γ σ

\end{code}

We define the concept of a closed term. A closed term is a term without an
environment.

\begin{code}

Closed : LType → 𝓤₀ ̇
Closed = Term []

\end{code}

We define a translation from LTypes to Agda Types:
- Naturals numbers, or `nat`s in our language translate to Agda natural numbers.
- Lists translate to Agda lists of natural numbers.
- Function types are translated recursively.

\begin{code}

⟦_⟧ : LType → 𝓤₀ ̇
⟦ nat ⟧ = ℕ
⟦ list ⟧ = List ℕ
⟦ σ ⇒ τ ⟧ = ⟦ σ ⟧ → ⟦ τ ⟧

\end{code}

We define the concept of the environment, which is the vector of values for
variables currently in scope.

An `Env` takes a `Ctx` of length n, which specifies the type of the values in
in the `Env`.

The [] constructor creates an empty environment, which also has an empty
context.

The _∷E_ constructor takes an environment with a context Γ, and a value of the
corresponding Agda type to type τ, and returns an environment with a context
(τ ∷ Γ).

Therefore, the type of a value at index i of an environment will be given
by the Agda translation of the type at index i of its context.

\begin{code}

infixr 5 _∷E_
data Env : {n : ℕ} → Ctx n → 𝓤₀ ̇  where
 [] : Env []
 _∷E_ : {n : ℕ} {Γ : Ctx n } {τ : LType} → ⟦ τ ⟧ → Env Γ → Env (τ ∷ Γ)

\end{code}

We define a function to look up a value in an environment using its index i.

\begin{code}

lookup-env : {n : ℕ} {Γ : Ctx n} (i : Fin n) → Env Γ → ⟦ Γ !! i ⟧
lookup-env 𝟎 (x ∷E _) = x
lookup-env (suc m) (x ∷E env) = lookup-env m env

\end{code}

We can now define the semantics of our language.

We begin by defining a helper function that defines the semantics of an
`if_then_else_` statement.

If the first natural number argument is zero, we interpret this as true,
and return the first branch (the second argument).

If not, we return the second branch (the third argument).

\begin{code}

if'_then'_else'_ : {X : 𝓤₀ ̇ } → ℕ → X → X → X
if' zero then' x else' y = x
if' succ _ then' x else' y = y

\end{code}

Since the definitions of the helper functions for the semantics for natural
number recursion and list recursion depend on the main function defining the
semantics of our language, which in turn need to call these helpers, we must
specify the types of the helper functions first.

\begin{code}

nat-rec : {n : ℕ} {σ : LType} {Γ : Ctx n}
        → Env Γ
        → (m : ℕ)
        → (base : Term Γ σ)
        → (f : Term Γ (σ ⇒ σ))
        → ⟦ σ ⟧

list-rec : {σ : LType} {n : ℕ} {Γ : Ctx n}
         → Env Γ
         → (l : List ℕ)
         → (base : Term Γ σ)
         → (f : Term Γ (σ ⇒ nat ⇒ σ))
         → ⟦ σ ⟧

\end{code}

We define the semantics of our language, which take a environment with context Γ
and a term with context Γ and t. Often we need to use  recursion to evaluate the
semantics of a sub term.

The semantics of `var i` are given by `lookup-env`: we return the element at
index i of the environment.

The semantics of `zero` is simply the Agda term `zero`.

The semantics of `suc t` is the natural number successor of the evaluation of
`t` with the environment.

The semantics of `pred t` is the natural number predecessor of the evaluation of
`t` with the environment.

The semantics of `nil` is simply an empty Agda list.

The semantics of `cons t l` is the evaluation of the term `t` prepended to the
evaluation of the term `l`.

The semantics of `if_then_else_` is given by the above helper function
`if'_then'_else'_`.

The semantics of `t ∙ u` is the evaluation of `t` applied to the evaluation
of `u`.

The semantics of `lam σ t` is an Agda function that takes an argument x
of the type of the Agda translation of σ and returns the evaluation of t
with x prepended to the environment.

The semantics of `nrec t u v` and `lrec t u v` are given by the helper
functions `nat-rec` and `list-rec`.

\begin{code}

_[_]ₑ : {n : ℕ} {Γ : Ctx n} {τ : LType} → Env Γ → Term Γ τ → ⟦ τ ⟧
env [ var i ]ₑ = lookup-env i env
env [ zero ]ₑ = zero
env [ suc t ]ₑ = succ (env [ t ]ₑ)
env [ pred t ]ₑ = pred' (env [ t ]ₑ)
env [ nil ]ₑ = []
env [ cons t l ]ₑ = (env [ t ]ₑ) ∷ (env [ l ]ₑ)
env [ if t then u else v ]ₑ
 = if' (env [ t ]ₑ) then' (env [ u ]ₑ) else' (env [ v ]ₑ)
env [ t ∙ u ]ₑ = (env [ t ]ₑ) (env [ u ]ₑ)
env [ lam σ t ]ₑ = λ x → (x ∷E env) [ t ]ₑ
env [ nrec t u v ]ₑ = nat-rec env (env [ t ]ₑ) u v
env [ lrec t u v ]ₑ = list-rec env (env [ t ]ₑ) u v

\end{code}

`nat-rec` defines the semantics of natural number recursion.

When the first argument, which is the number we are recursing on, is zero, we
return the evaluation of the second argument, which is the base case, using
the environment.

Otherwise, we let the number we are recursing on equal m + 1. We apply the
evaluation of the third argument, which is the function applied on each step of
the recursion, to a recursive call to `nat-rec` on m.

\begin{code}

nat-rec env zero base f = env [ base ]ₑ
nat-rec env (succ m) base f = (env [ f ]ₑ) (nat-rec env m base f)

\end{code}

`list-rec` defines the semantics of list recursion.

When the first argument, which is the list we are recursing on, is empty, we
return the evaluation of the second argument, which is the base case, using
the environment.

Otherwise, we let the head of the list we are recursing on equal m, and the tail
equal l. We apply the evaluation of the third argument, which is the function
applied on each step of the recursion, to a recursive call to `list-rec` on
`l`, and `x`.

\begin{code}

list-rec env [] base f = env [ base ]ₑ
list-rec env (x ∷ l) base f = (env [ f ]ₑ) (list-rec env l base f) x

\end{code}