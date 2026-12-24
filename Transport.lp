// transport

require open Stdlib.Eq;

symbol transport [a] (p: τ a → Set) [x y: τ a] : π (x = y) → τ (p x) → τ (p y);

rule transport _ (eq_refl _) $u ↪ $u;
