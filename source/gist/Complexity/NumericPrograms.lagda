Theo Hepburn, started 9 December 2026

We define two simple programs in our language: `double`, which doubles a natural
number, and `is-even`, which checks whether a natural number is even.

We prove the correctness of both.

\begin{code}

{-# OPTIONS --safe --without-K #-}

module gist.Complexity.NumericPrograms where

open import MLTT.Spartan
open import MLTT.Fin
open import gist.Complexity.Language
open import Naturals.Double renaming (double to double')

\end{code}

Program to double a natural number.

We first define a helper function `add-two`, which adds two to the argument.

Our program `double` recurses on the argument. Starting with 0 as the base case,
on each recursion, we call `add-two` to add 2.

\begin{code}

add-two : {n : ℕ} {Γ : Ctx n} → Term Γ (nat ⇒ nat)
add-two = lam nat (suc (suc (var 𝟎)))

double : Closed (nat ⇒ nat)
double = lam nat (nrec (var 𝟎) zero add-two)

\end{code}

Correctness of the `double` program.

We first show that the recursive call of our `double` program produces the same
result regardless of any environment that is present.

When the input m ＝ 0, we have 0 on both sides, since on both sides
we just return the base case 0.

Otherwise, let m = m' + 1. By the inductive hypothesis, we have the
same on both sides for m'. For m' + 1, the extra recursive step adds
2 on both sides, so the equality is preserved.

\begin{code}

double-env-lemma : {n₁ n₂ : ℕ} {Γ₁ : Ctx n₁} {Γ₂ : Ctx n₂}
                   {env₁ : Env Γ₁} {env₂ : Env Γ₂}
                 → (m : ℕ)
                 → nat-rec env₁ m zero add-two
                 ＝ nat-rec env₂ m zero add-two
double-env-lemma zero = refl
double-env-lemma (succ m) = ap (succ ∘ succ) (double-env-lemma m)

\end{code}

To show that our `double` program is correct, we prove that for any input n,
the output, when the semantics of the program are evaluated using an empty
environment, is always equal to `double' n`, where `double'` is an Agda function
that takes a natural number and doubles it.

When the input n ＝ 0, we have 0 on both sides.

Otherwise, let n = n' + 1.

On the left hand side, we have a recursive call with an environment containing
n, plus 2. The inductive hypothesis only applies when the environment contains
n', so we have to use `double-env-lemma` to show that this is equal to the same
recursive call but with an environment containing n', plus 2.

We can then just add 2 to both sides of the inductive hypothesis to prove
the equality.

\begin{code}

double-correctness : (n : ℕ) → ([] [ double ]ₑ) n ＝ double' n
double-correctness zero = refl
double-correctness (succ n) =
 succ (succ (nat-rec (succ n ∷E []) n zero add-two)) ＝⟨ I ⟩
 succ (succ (nat-rec (n ∷E []) n zero add-two))      ＝⟨ II ⟩
 succ (succ (double' n)) ∎
  where
   I = ap (succ ∘ succ) (double-env-lemma n)

   II = ap (succ ∘ succ) (double-correctness n)

\end{code}

Definition of an `is-even` program, which checks if a natural number
is even. It returns 0 if so and 1 otherwise.

We first define a `not` program. If the input to `not` is 0, we return 1,
and 0 otherwise.

In `is-even`, we simply recurse on the input n, applying `not` n times, starting
with 0.

\begin{code}

not : {n : ℕ} {Γ : Ctx n} → Term Γ (nat ⇒ nat)
not = lam nat (if var 𝟎 then suc zero else zero)

is-even : Closed (nat ⇒ nat)
is-even = lam nat (nrec (var 𝟎) zero not)

\end{code}

Proof of correctness for `is-even`.

We first show that the recursive call of our `is-even` program produces the same
result regardless of any environment that is present.

When the input m ＝ 0, we have 0 on both sides, since on both sides
we just return the base case 0.

Otherwise, let m = m' + 1. By the inductive hypothesis, we have the same on both
sides for m'. For m' + 1, the recursive call for m' is used as the condition
in the same `if'_then'_else'_` statement, which returns 1 if the recursive call
is 0, and 1 otherwise. Therefore, by the inductive hypothesis, the equality
holds.

\begin{code}

is-even-env-lemma : {m₁ m₂ : ℕ} {Γ₁ : Ctx m₁} {Γ₂ : Ctx m₂}
                    {env₁ : Env Γ₁} {env₂ : Env Γ₂}
                  → (n : ℕ)
                  → nat-rec env₁ n zero not
                  ＝ nat-rec env₂ n zero not
is-even-env-lemma zero = refl
is-even-env-lemma (succ n)
 = ap (λ z → if' z then' 1 else' 0) (is-even-env-lemma n)

\end{code}

To complete the correctness proof, we define an Agda function `my-even` on
natural numbers that has the behaviour we want to show that `is-even` has.

For the input 0, we return 0, as 0 is even.

Otherwise, for an input n = n' + 1, if `my-even n'` is 0, which means that n' is
even, we return 1, as n' + 1 will be odd. Otherwise, which means that n' is odd,
we return 0, as n' + 1 will be even.

\begin{code}

my-even : ℕ → ℕ
my-even zero = 0
my-even (succ n) = if' my-even n then' 1 else' 0

\end{code}

To show that our `is-even` program is correct, we prove that for any input n,
the output, when the semantics of the program are evaluated using an empty
environment, is always equal to `my-even n`.

When the input n ＝ 0, we have 0 on both sides.

Otherwise, let n = n' + 1.

On the left hand side, we have a recursive call, with an environment containing
n, used as the condition for an `if'_then'_else'_` statement that returns 1
if the recursive call is 0, and 0 otherwise.

By `is-even-env-lemma`, this is equal to the same statement, but with n' in the
environment rather than n. 

We then wrap the inductive hypothesis in the aforementioned `if'_then'_else'`
statement to prove the equality.

\begin{code}

is-even-correctness : (n : ℕ) → ([] [ is-even ]ₑ) n ＝ my-even n
is-even-correctness zero = refl
is-even-correctness (succ n) =
 if' nat-rec (succ n ∷E []) n zero not then' 1 else' 0 ＝⟨ I ⟩
 if' nat-rec (n ∷E []) n zero not then' 1 else' 0      ＝⟨ II ⟩
 if' my-even n then' 1 else' 0 ∎
  where
   I = is-even-env-lemma (succ n)

   II = ap (λ z → if' z then' 1 else' 0) (is-even-correctness n)

\end{code}