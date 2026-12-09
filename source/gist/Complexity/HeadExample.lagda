Theo Hepburn, started 9 December 2026

Contains a program that finds the head of a list in our language.

We prove that `head` is correct and is constant time when using a lazy
evaluation strategy but linear time, and not constant time, when using an eager
evaluation strategy.

\begin{code}

{-# OPTIONS --safe --without-K #-}

module gist.Complexity.HeadExample where

open import MLTT.Spartan
open import MLTT.Fin
open import MLTT.List
open import gist.Complexity.Language

\end{code}

We define a program that returns the head (first element of a list).
If the list is empty, we return 0 as a default value.

We first define a helper program `return-second-arg`, which takes two natural
number arguments and returns the second, throwing away the first.

In `head`, we perform list recursion on the input list, with 0 as the base case.
If the list is empty, we therefore return 0. Otherwise, starting from the rear
of the list, we call `return-second-arg`, which returns the current element of
the list, passing it to the next recursive call. On the final call, which is
on the head of the list, the head is therefore returned.

Because Agda uses lazy evaluation, only this "final" recursive call is made,
since the result of the others is not used.

\begin{code}

return-second-arg : {n : ℕ} {Γ : Ctx n} → Term Γ (nat ⇒ nat ⇒ nat)
return-second-arg = lam nat (lam nat (var 𝟎))

head : {n : ℕ} {Γ : Ctx n} → Term Γ (list ⇒ nat)
head = lam list (lrec (var 𝟎) zero return-second-arg)

\end{code}

We show correctness by showing that the output of the `head` program is always
the same as that of the Agda function `list-head` whose behaviour we want
`head` to be equivalent to.

\begin{code}

list-head : List ℕ → ℕ
list-head [] = zero
list-head (x ∷ _) = x

\end{code}

If the input list is empty, we return 0 on both sides.

If not, on both sides we simply return the first element of the list and throw
away the tail.

\begin{code}

head-correctness : {n : ℕ} {Γ : Ctx n} {env : Env Γ}
                 → (l : List ℕ)
                 → (env [ head ]ₑ) l ＝ list-head l
head-correctness [] = refl
head-correctness (_ ∷ _) = refl