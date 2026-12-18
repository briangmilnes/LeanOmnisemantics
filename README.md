# Omnisemantics in Lean

A Lean 4 port of Charguéraud's Rocq development of omnisemantics, the `omni/` directory of
formalmetacoq at commit `1308fc3`
(https://github.com/charguer/formalmetacoq/tree/1308fc3/omni), together with the
omnisemantics type-soundness proofs of its `ln/` directory.

The semantics are from A. Charguéraud, A. Chlipala, A. Erbsen, and S. Gruetter, "Omnisemantics:
Smooth Handling of Nondeterminism", ACM Transactions on Programming Languages and Systems 45(1),
2023 (https://doi.org/10.1145/3579834). An omni-semantics relates a program to a postcondition,
the set of outcomes it may reach, rather than to a single outcome; nondeterminism, divergence,
and the frame rule of separation logic then follow from induction or coinduction on one
judgment.

The language is an untyped call-by-value imperative λ-calculus with named variables, a heap of
`ℕ`-indexed locations, and the primitives `ref`, `get`, `set`, `free`, `rand`, `div`. The port
covers:

- the support libraries for variables and finite maps;
- the standard small-step and big-step semantics and their equivalence;
- the omni-small-step and omni-big-step semantics, inductive and coinductive, and their
  equivalence with the standard ones for total correctness, partial correctness, and divergence;
- compiler correctness from forward simulation (§6.2 of the paper);
- separation logic on each semantics, including separation logic with ghost state and time
  credits;
- type soundness of STLC with references and of System F<: by omni-small-step and
  co-omni-big-step (§4 of the paper).

It depends on CSLib `5d861be6` (`lakefile.toml`), which brings Mathlib `31ce06ea`; the
toolchain is Lean v4.37.0-rc1 (`lean-toolchain`).

License: MIT (`LICENSE`), including the notice of Charguéraud's Rocq development.

## Building

```
git clone https://github.com/briangmilnes/LeanOmnisemantics
cd LeanOmnisemantics
lake exe cache get   # prebuilt Mathlib
lake build
```

## Build status

`lake build` from a fresh clone (2026-12-17): 18,369 jobs, 0 errors, 0 warnings, 0 `sorry`,
0 `axiom` declarations. `#print axioms` for the 23 main results below (25 declarations, counting
`omnismall_equiv_red` and both halves of row 21): `propext`, `Classical.choice`, `Quot.sound`.

## Files

Each Lean file is a port of one Rocq file and opens with a header comment that links its Rocq
source at commit `1308fc3`. Where the Lean differs from the Rocq, the header has a correspondence
table: library replacements, notations, tactics, modules, and renamings. Theorem names are the
Rocq lemma names. Theorem counts are `grep -cE '^(@[...] )?(theorem|lemma)'`. The rows are in
import order; read them in this order.

| # | Lean file | Rocq lines | Rocq lemmas | Lean lines | Lean theorems | Contents |
| - | --------- | ---------- | ----------- | ---------- | ------------- | -------- |
| 1 | `Omnisemantics/LibSepVar.lean` | 168 | 7 | 116 | 8 | variables as strings, `var_eq`, `var_seq`, tactic `case_var` |
| 2 | `Omnisemantics/LibSepFmap.lean` | 1,263 | 92 | 918 | 106 | finite maps on Mathlib `Finmap`, the partial-function layer, fresh locations, tactics `rew_disjoint`, `fmap_disjoint`, `rew_fmap`, `fmap_eq` |
| 3 | `Omnisemantics/Syntax.lean` | 151 | 0 | 104 | 0 | values, terms, primitives, state, substitution |
| 4 | `Omnisemantics/Hprop.lean` | 108 | 5 | 58 | 5 | heap predicates, `==>`, `===>`, `Any`, `Empty` |
| 5 | `Omnisemantics/Small.lean` | 601 | 27 | 500 | 31 | `step`, `steps`, `stepsinto`, `costepsinto`, `partial'`, safety, correctness |
| 6 | `Omnisemantics/Big.lean` | 94 | 0 | 84 | 1 | `big`, `codiv` |
| 7 | `Omnisemantics/EquivSmallBig.lean` | 124 | 5 | 91 | 5 | `big_iff_steps` |
| 8 | `Omnisemantics/OmniSmall.lean` | 345 | 16 | 310 | 16 | `omnismall`, `eventually`, `ostepsinto` |
| 9 | `Omnisemantics/OmniBig.lean` | 982 | 29 | 1,066 | 43 | `omnibig`, `coomnibig`, `bigterminates`, `bigsafe`, bind rule and frame, `pomnibig`, compiler correctness |
| 10 | `Omnisemantics/EquivOmni.lean` | 405 | 15 | 360 | 15 | `stepsinto_eq_omnibig`, `coomnibig_eq_partial`, `stepsinf_eq_coomnidiv` |
| 11 | `Omnisemantics/SepLogicCommon.lean` | 357 | 24 | 311 | 26 | `hempty`, `hsingle`, `hstar`, `hexists`, `hforall`, `hpure`, `hwand`, `qwand`; tactics `xsimpl`, `xchange` |
| 12 | `Omnisemantics/SepLogicSmall.lean` | 221 | 16 | 249 | 18 | triples on `stepsinto`, `stepsinto_frame` |
| 13 | `Omnisemantics/SepLogicOmniBig.lean` | 192 | 16 | 181 | 16 | triples on `omnibig`, `omnibig_frame` |
| 14 | `Omnisemantics/SepLogicOmniSmall.lean` | 271 | 24 | 246 | 24 | triples on `ostepsinto`, `omnismall_frame`, `eventually_frame` |
| 15 | `Omnisemantics/SepLogicWithGhostOmniBig.lean` | 1,853 | 144 | 1,258 | 144 | separation logic with ghost state (`class GhostState`), time credits, `triple_sound`, `TickImpl` |
| | Total | 7,135 | 420 | 5,852 | 458 | |

The 420 Rocq lemmas are all ported under their Rocq names; `stepsinto_let`, stated in both
`Small.v` and `EquivOmni.v`, has one Lean copy.

## Models: type soundness by omnisemantics

`Omnisemantics/Models/` ports the type-soundness applications of §4 of the paper. They come
from formalmetacoq's `ln/` directory, not from `omni/`: each Rocq file defines its own omni
judgment for a locally nameless language and uses TLC's `LibLN`. The Lean files use CSLib's
locally nameless infrastructure instead (`HasFresh`, `Finset` cofinite quantification,
`Context`), and do not import the files of the table above.

| # | Lean file | Rocq file | Rocq lines / lemmas | Lean lines / theorems | Namespace |
| - | --------- | --------- | ------------------- | --------------------- | --------- |
| 1 | `Models/STLC/STLC_Ref_Definitions.lean` | `ln/STLC_Ref_Definitions.v` | 274 / 0 | 246 / 0 | `Omni.Models.STLC_Ref` |
| 2 | `Models/STLC/STLC_Ref_Infrastructure.lean` | `ln/STLC_Ref_Infrastructure.v` | 251 / 14 | 290 / 16 | `Omni.Models.STLC_Ref` |
| 3 | `Models/STLC/STLC_Ref_Soundness_Common.lean` | `ln/STLC_Ref_Soundness_Common.v` | 85 / 4 | 227 / 20 | `Omni.Models.STLC_Ref` |
| 4 | `Models/STLC/STLC_Ref_Soundness_OmniBig.lean` | `ln/STLC_Ref_Soundness_OmniBig.v` | 311 / 8 | 274 / 11 | `Omni.Models.STLC_Ref.Soundness_OmniBig` |
| 5 | `Models/STLC/STLC_Ref_Soundness_OmniSmall.lean` | `ln/STLC_Ref_Soundness_OmniSmall.v` | 196 / 3 | 365 / 10 | `Omni.Models.STLC_Ref.Soundness_OmniSmall` |
| 6 | `Models/Fsub/Fsub_Soundness_OmniSmall.lean` | `ln/Fsub_Soundness_OmniSmall.v` | 109 / 2 | 290 / 8 | `Omni.Models.Fsub` |
| | Total | | 1,226 / 31 | 1,692 / 65 | |

- `Models/Fsub/` is built on CSLib's System F<: (`Cslib/Languages/LambdaCalculus/LocallyNameless/Fsub/`),
  not on a port of the Rocq `Fsub_Definitions.v`, `Fsub_Infrastructure.v`, and `Fsub_Soundness.v`.
  CSLib's language adds `let'`, `inl`, `inr`, and `case`, so `omnismall` has the 5 rules of the
  Rocq file plus 7. `omnismall_soundness_result` follows the Rocq proof;
  `omnismall_soundness_result'` derives the same statement from CSLib's `Typing.progress` and
  `Typing.preservation`.
- At commit `1308fc3`, `ln/STLC_Ref_Soundness_OmniSmall.v` assumes `omnismall_equiv_red` as a
  `Parameter`, and that `Parameter` is false: `omnismall_app_1` and `omnismall_set_1` lack the
  premise `term t2` of `red_app_1` and `red_set_1`, and `omnismall_rand` lacks the premise
  `sto_ok mu` of `red_rand`. The configuration `(trm_app (trm_rand (trm_int 0)) (trm_bvar 0), empty)`
  satisfies `omnismall _ (fun _ => True)` but has no reduction step, and Coq 8.20.1 accepts a proof
  of `False` from the `Parameter`. The Lean port proves `omnismall_equiv_red` with the extra
  hypotheses `term c.1` and `sto_ok c.2`, which every well-typed configuration satisfies, and
  derives `soundness` from it. A fix for the Rocq file, which adds the three premises and proves
  the `Parameter`, is https://github.com/charguer/formalmetacoq/pull/1.
- `coomnibig_soundness_result_without_guard_condition` ends in `Abort` in Rocq, because Rocq's
  guard condition rejects the `cofix`; Lean states it and proves it from
  `coomnibig_soundness_result`.

## Main results

| # | Theorem | File | Statement |
| - | ------- | ---- | --------- |
| 1 | `big_iff_steps` | `EquivSmallBig` | `big s t s' v ↔ steps s t s' (trm_val v)` |
| 2 | `costepsinto_eq_partial` | `Small` | `costepsinto = partial'` |
| 3 | `costeps_eq_stepsinf` | `Small` | `costeps = stepsinf` |
| 4 | `omnismall_iff_step_st` | `OmniSmall` | `omnismall s t P ↔` progress `∧` every step satisfies `P` |
| 5 | `eventually_eq_seventually` | `OmniSmall` | `eventually = seventually` |
| 6 | `ostepsinto_eq_stepsinto` | `OmniSmall` | `ostepsinto = stepsinto` |
| 7 | `omnibig_iff_bigterminates_and_post` | `OmniBig` | `omnibig s t Q ↔ bigterminates s t ∧` every `big` output satisfies `Q` |
| 8 | `coomnibig_iff_bigsafe_and_post` | `OmniBig` | `coomnibig s t Q ↔ bigsafe s t ∧` every `big` output satisfies `Q` |
| 9 | `Bind.omnibig_frame` | `OmniBig` | the frame property, with the separating conjunction |
| 10 | `pomnibig_characterizes_strongestpost` | `OmniBig` | `pomnibig s t Q → Q = strongestpost s t` |
| 11 | `pomnibig_of_omnibig` | `OmniBig` | `omnibig s t Q → pomnibig s t (strongestpost s t)` |
| 12 | `compile_correct` | `OmniBig` | omni-forward-preservation implies correctness for terminating programs |
| 13 | `stepsinto_eq_omnibig` | `EquivOmni` | `stepsinto = omnibig` |
| 14 | `omnibig_iff_ostepsinto` | `EquivOmni` | `omnibig = ostepsinto` |
| 15 | `coomnibig_eq_partial` | `EquivOmni` | `coomnibig = partial'` |
| 16 | `stepsinf_eq_coomnidiv` | `EquivOmni` | `stepsinf = coomnidiv` |
| 17 | `SepLogicSmall.triple_frame` | `SepLogicSmall` | the frame rule for small-step triples |
| 18 | `SepLogicOmniBig.triple_frame` | `SepLogicOmniBig` | the frame rule for omni-big-step triples |
| 19 | `SepLogicOmniSmall.triple_frame` | `SepLogicOmniSmall` | the frame rule for omni-small-step triples |
| 20 | `SLGhost.triple_sound` | `SepLogicWithGhostOmniBig` | triples with ghost state are sound for `omnibig` |
| 21 | `Soundness_OmniSmall.soundness_of_omnismall_soundness`, `omnismall_soundness_result` | `Models/STLC/STLC_Ref_Soundness_OmniSmall` | STLC with references is type sound, by omni-small-step |
| 22 | `Soundness_OmniBig.coomnibig_soundness_result` | `Models/STLC/STLC_Ref_Soundness_OmniBig` | STLC with references is type sound, by co-omni-big-step |
| 23 | `Fsub.omnismall_soundness_result` | `Models/Fsub/Fsub_Soundness_OmniSmall` | System F<: is type sound, by omni-small-step |

## Differences from the Rocq development

Each file's header table lists its differences in full. The ones that affect several files:

| # | Rocq | Lean | Reason |
| - | ---- | ---- | ------ |
| 1 | TLC finite maps: record `fmap` of a partial function and a finiteness proof (`LibSepFmap.v`) | `fmap A B := Finmap (fun _ : A => B)`; every Rocq operation defined from the Mathlib operation, with `fmap_data_*` lemmas showing it computes the Rocq partial function; table in `LibSepFmap.lean` | Mathlib already has finite maps |
| 2 | TLC classical logic (`If`, `Inhab`, `arbitrary`) | `[DecidableEq A]` on map keys, `Classical` for `Prop`-valued filters, `Inhabited` and `default` | Mathlib's `Finmap` operations need decidable key equality |
| 3 | `Z.quot` | `Int.tdiv` | both truncate toward zero |
| 4 | `CoInductive` with `cofix` | Lean `coinductive`; `X.coind` is the coinduction principle in functor form | Lean has no `cofix` |
| 5 | none | `costepsinto.functor_*`, `coomnibig.functor_*` intro lemmas (13) | Lean allows the internal functor constructors only in the defining module |
| 6 | `partial` | `partial'` | `partial` is a Lean keyword |
| 7 | `Empty` | `Omni.Empty` where the bare name would be ambiguous | collides with Lean's empty type |
| 8 | coercion `trm_app >-> Funclass`; coercion `loc >-> val` | explicit `trm_app`; explicit `val_loc` | Lean's coercion to functions does not chain through `prim → val → trm`; a `Coe ℕ val` would apply to every numeral |
| 9 | `stepsinto_let` in both `Small.v` and `EquivOmni.v` | one copy, in `Small.lean` | identical statements; Lean has one namespace |
| 10 | `coomnibig_inv_step` by `induction t` | structural recursion on `t` | Lean's `induction` tactic does not handle the mutual `trm`/`val` type |
| 11 | `Parameter compile`, `Parameter omni_forward_preservation_for_compile` | section `variable`s | avoids adding axioms |
| 12 | `SepLogic*.v` each define `triple` at top level, and are never loaded together | namespaces `Omni.SepLogicSmall`, `Omni.SepLogicOmniBig`, `Omni.SepLogicOmniSmall`, `Omni.SLGhost`, `Omni.SLCredits` | the root module imports all of them |
| 13 | module types and functors (`GhostState`, `SLGhost`, `GhostStateCredits`, `Tick`) in `SepLogicWithGhostOmniBig.v` | `class GhostState`, namespaces with `variable [GhostState heap]`, an `instance`, `structure Tick` | Lean has no module system; each `Parameter` becomes a class or structure field, so no axiom is added |
| 14 | notations `\[]`, `\[P]`, `~~>`, `\*`, `\*+`, `\-*`, `\--*`, `\exists`, `\forall` | the same tokens, scoped in `Omni.SepLogic` | precedences rescaled to Lean's |
| 15 | Ltac tactics (`xsimpl`, `xchange`, `fmap_eq`, `fmap_disjoint`, `case_var`, …) and `Hint` databases | Lean macros and `elab`s with the same names; no hint databases | the generic-heap `xsimpl` in `SepLogicWithGhostOmniBig.lean` handles fewer cases than the one in `SepLogicCommon.lean` (see that file's table) |
| 16 | `Parameter omnismall_equiv_red` in `ln/STLC_Ref_Soundness_OmniSmall.v` | a theorem with the hypotheses `term c.1` and `sto_ok c.2` | the `Parameter` is false; see the Models section |

Added theorems with no Rocq counterpart include the `fmap_data_*` lemmas and helper lemmas in
`LibSepFmap`, the 5 `coind` principles, the 13 functor intro lemmas, `strongestpost_eq_exactly`,
`costepsinto_val_inv`, `reducible_frame` and `step_frame_inv` in `SepLogicSmall`, and the
`xsimpl` helper lemmas in `SepLogicCommon`.
