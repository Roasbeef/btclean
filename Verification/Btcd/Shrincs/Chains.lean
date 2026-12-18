import Shrincs.Compress
import Shrincs.Address

/-!
  # `(*hasher).chains`

  `lanes.go`'s `chains(adrs, x, from, to)` runs the WOTS chains of one key:
  chain `c` starts from the 16 bytes `x[16c:16c+16]` at step `from[c]` and
  takes `to[c] - from[c]` `hashF` steps, the address of step `j` carrying
  chain `c` and step `j`. The chains run four at a time through the hasher's
  lanes: a bucket sort orders the chains by step count, longest first, into a
  `todo` queue; up to four start with `lanes.set`; each round `compress`es
  the active lanes, then every lane either advances one step (rewriting its
  step word and message in place), or finishes, copying its node back into
  `x` and either starting the next chain from `todo` in its slot or, with
  the queue empty, taking the last active lane's slot.

  The model in `ChainsModel` names a chain's value after `s` steps,
  `cval stepf X Fn c s`, and the bytes of `x` in a state, `xbytes`: a chain
  still queued or running in a lane keeps its input chunk, a finished chain
  holds its final value. `SlotsOK` is the slot invariant (at most four
  slots, the queue and the slots disjoint, each slot strictly before its
  last step), with one lemma per transition: `fill`, `advance`, `restart`
  and `swap`. `LanesOK` ties the slots to the `running` array and the lane
  tails.

  Assumptions beyond `HasherHyps`:
  - `SliceToNodePtrContract`: Go's conversion `(*node)(x[16c:])` returns the
    slice's pointer. The Perennial semantics in this snapshot has no step
    for a slice-to-array-pointer conversion, so it is a hypothesis.
  - `[lane.TypeAssumptions]`: the generated proof file has no instances for
    the `lane` struct; this module defines them over the assumption.

  Checked claims:
  - `wpChains`: `chains(adrs, x, from, to)` leaves chunk `c < k` of `x` at
    `chainSteps (hashF pkSeed (adr c ·)) chunk from[c] (to[c] - from[c])`,
    and gives back the hasher, the address and both step slices.
  - `firsts_succ`, `nexts_succ`, `lastWith_some`, `lastWith_none`: the bucket
    sort's arrays after each chain.
  - `SlotsOK.fill`, `SlotsOK.advance`, `SlotsOK.restart`, `SlotsOK.swap`:
    the slot invariant across each transition, with `xcur` unchanged away
    from a finished chain.
  - `xbytes_update`, `xbytes_chunk`: `x` changes only in a finished chain's
    chunk.
  - `compressOuts_slots`: after `compress`, lane `p`'s output is its chain
    one step further.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo
namespace ChainsModel

open TxscriptCrypto (ofU8 toU8)

/-- The largest chain below `b` whose step count under `st` is `s`. -/
def lastWith (st : Nat → Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | b + 1, s => if st b = s then some b else lastWith st b s

/-- The chainLink byte for an optional chain: zero for none, the chain index plus
one otherwise. -/
def chainLink : Option Nat → w8
  | none => 0
  | some c => BitVec.ofNat 8 (c + 1)

/-- After `b` chains are sorted, bucket `s` starts at the chainLink to the largest of
them with `s` steps. -/
def firsts (st : Nat → Nat) (b : Nat) : List w8 :=
  (List.range 16).map (fun s => chainLink (lastWith st b s))

/-- After `b` chains are sorted, entry `c + 1` for `c < b` links to the next
smaller chain with the same step count; the other entries are zero. -/
def nexts (st : Nat → Nat) (b : Nat) : List w8 :=
  (List.range 36).map (fun j =>
    if j = 0 ∨ b < j then 0 else chainLink (lastWith st (j - 1) (st (j - 1))))

/-- If `lastWith st b s` is `some c`, then `c < b`, chain `c` has `s` steps,
and no chain strictly between `c` and `b` has `s` steps. -/
theorem lastWith_some {st : Nat → Nat} {b s c : Nat} (h : lastWith st b s = some c) :
    c < b ∧ st c = s ∧ ∀ c', c < c' → c' < b → st c' ≠ s := by
  induction b with
  | zero => simp [lastWith] at h
  | succ b ih =>
    simp only [lastWith] at h
    split_ifs at h with hb
    · cases h
      exact ⟨by omega, hb, fun c' h1 h2 => by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, h2, fun c' hc1 hc2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc2 with h4 | h4
      · exact h3 c' hc1 h4
      · subst h4; exact hb

/-- If `lastWith st b s` is `none`, no chain below `b` has `s` steps. -/
theorem lastWith_none {st : Nat → Nat} {b s : Nat} (h : lastWith st b s = none) :
    ∀ c < b, st c ≠ s := by
  induction b with
  | zero => intro c hc; omega
  | succ b ih =>
    simp only [lastWith] at h
    split_ifs at h with hb
    intro c hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h4 | h4
    · exact ih h c h4
    · subst h4; exact hb

/-- When the linked chain index plus one fits a byte, the link byte is zero
exactly when there is no chain. -/
theorem link_eq_zero {o : Option Nat} (h : ∀ c, o = some c → c + 1 < 256) :
    chainLink o = 0 ↔ o = none := by
  cases o with
  | none => simp [chainLink]
  | some c =>
    have := h c rfl
    simp only [chainLink, reduceCtorEq, iff_false]
    intro h'
    have := congrArg BitVec.toNat h'
    simp at this
    omega

/-- Setting bucket `st b` of `firsts st b` to the link to chain `b` gives
`firsts st (b + 1)`. -/
theorem firsts_succ (st : Nat → Nat) (b : Nat) :
    (firsts st b).set (st b) (chainLink (some b)) = firsts st (b + 1) := by
  apply List.ext_getElem
  · simp [firsts]
  · intro n h1 h2
    simp only [firsts, List.getElem_set, List.getElem_map, List.getElem_range, lastWith]
    split_ifs <;> rfl

/-- Setting entry `b + 1` of `nexts st b` to the link to the previous chain
with `st b` steps gives `nexts st (b + 1)`. -/
theorem nexts_succ (st : Nat → Nat) (b : Nat) (hb : b + 1 < 36) :
    (nexts st b).set (b + 1) (chainLink (lastWith st b (st b))) = nexts st (b + 1) := by
  apply List.ext_getElem
  · simp [nexts]
  · intro n h1 h2
    simp only [nexts, List.getElem_set, List.getElem_map, List.getElem_range]
    split_ifs with h3 <;> first | rfl | omega | skip
    all_goals (subst h3; simp)

/-- A list of 16-byte chunks: its first `16 c` bytes are its first `c` chunks. -/
theorem concat_take_chunks (L : List (List UInt8)) (h : ∀ y ∈ L, y.length = 16) (c : Nat) :
    (BtcLean.Shrincs.concat L).take (16 * c) = BtcLean.Shrincs.concat (L.take c) := by
  induction L generalizing c with
  | nil => simp [BtcLean.Shrincs.concat]
  | cons a L ih =>
    cases c with
    | zero => simp [BtcLean.Shrincs.concat]
    | succ c =>
      have ha := h a (by simp)
      simp only [BtcLean.Shrincs.concat, List.flatten_cons, List.take_succ_cons] at ih ⊢
      rw [show 16 * (c + 1) = a.length + 16 * c by omega, List.take_length_add_append,
        ih (fun y hy => h y (by simp [hy]))]

/-- A list of 16-byte chunks: dropping `16 c` bytes drops `c` chunks. -/
theorem concat_drop_chunks (L : List (List UInt8)) (h : ∀ y ∈ L, y.length = 16) (c : Nat) :
    (BtcLean.Shrincs.concat L).drop (16 * c) = BtcLean.Shrincs.concat (L.drop c) := by
  induction L generalizing c with
  | nil => simp [BtcLean.Shrincs.concat]
  | cons a L ih =>
    cases c with
    | zero => simp [BtcLean.Shrincs.concat]
    | succ c =>
      have ha := h a (by simp)
      simp only [BtcLean.Shrincs.concat, List.flatten_cons, List.drop_succ_cons] at ih ⊢
      rw [show 16 * (c + 1) = a.length + 16 * c by omega, List.drop_length_add_append,
        ih (fun y hy => h y (by simp [hy]))]

/-- Chunk `c` of a byte string: bytes `16 c` to `16 c + 16`. -/
def chunkAt (X : List UInt8) (c : Nat) : List UInt8 := (X.drop (16 * c)).take 16

/-- Chunk `c` of a concatenation of 16-byte chunks is the `c`-th chunkAt. -/
theorem chunk_concat (L : List (List UInt8)) (h : ∀ y ∈ L, y.length = 16) (c : Nat)
    (hc : c < L.length) : chunkAt (BtcLean.Shrincs.concat L) c = L[c] := by
  rw [chunkAt, concat_drop_chunks L h c, List.drop_eq_getElem_cons hc]
  simp only [BtcLean.Shrincs.concat, List.flatten_cons]
  rw [List.take_left' (h _ (List.getElem_mem hc))]

/-- Replacing bytes `16 c` to `16 c + 16` of a concatenation of 16-byte chunks
by 16 bytes `S` replaces chunkAt `c` by `S`. -/
theorem concat_set_chunk (L : List (List UInt8)) (h : ∀ y ∈ L, y.length = 16) (c : Nat)
    (hc : c < L.length) (S : List UInt8) :
    (BtcLean.Shrincs.concat L).take (16 * c) ++ S ++
        (BtcLean.Shrincs.concat L).drop (16 * c + 16) =
      BtcLean.Shrincs.concat (L.set c S) := by
  rw [concat_take_chunks L h c, show 16 * c + 16 = 16 * (c + 1) by omega,
    concat_drop_chunks L h (c + 1), List.set_eq_take_append_cons_drop]
  simp [hc, BtcLean.Shrincs.concat, List.flatten_append, List.append_assoc]

/-- The value of chain `c` at step `s`: the steps from `Fn c` up to `s` of
`stepf c`, from chunkAt `c` of `X`. -/
def cval (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8) (Fn : Nat → Nat)
    (c s : Nat) : List UInt8 :=
  BtcLean.Shrincs.chainSteps (stepf c) (chunkAt X c) (Fn c) (s - Fn c)

/-- At its first step a chain's value is its chunkAt of `X`. -/
theorem cval_start (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn : Nat → Nat) (c : Nat) : cval stepf X Fn c (Fn c) = chunkAt X c := by
  simp [cval, BtcLean.Shrincs.chainSteps]

/-- From step `s ≥ Fn c`, one more step applies `stepf c s`. -/
theorem cval_succ (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn : Nat → Nat) (c s : Nat) (h : Fn c ≤ s) :
    cval stepf X Fn c (s + 1) = stepf c s (cval stepf X Fn c s) := by
  unfold cval
  rw [show s + 1 - Fn c = (s - Fn c) + 1 by omega, chainSteps_succ]
  congr 1
  omega

/-- When every step keeps 16 bytes and `X` has a 16-byte chunkAt `c`, every
value of chain `c` is 16 bytes. -/
theorem cval_length (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn : Nat → Nat) (c s : Nat) (hstep : ∀ c j v, (stepf c j v).length = 16)
    (hX : 16 * c + 16 ≤ X.length) : (cval stepf X Fn c s).length = 16 :=
  BtcLean.Shrincs.chainSteps_length _ (fun j v _ => hstep c j v) _
    (by simp [chunkAt]; omega) _ _

/-- Facts about the running lanes of `chains`: `a ≤ 4` lanes, the pending
chains `P` (distinct, each with steps left), and slot `p < a` running chain
`sc p` at step `ss p`, a step before its end, with no chain in two places. -/
structure SlotsOK (k : Nat) (Fn Tn : Nat → Nat) (a : Nat) (P : List Nat) (sc ss : Nat → Nat) :
    Prop where
  /-- At most four lanes run. -/
  le4 : a ≤ 4
  /-- The pending chains are distinct. -/
  nodup : P.Nodup
  /-- Every pending chain exists and has steps left. -/
  memP : ∀ c ∈ P, c < k ∧ Fn c < Tn c
  /-- Every running slot holds an unfinished chain that is not pending. -/
  slot : ∀ p < a, sc p < k ∧ Fn (sc p) ≤ ss p ∧ ss p < Tn (sc p) ∧ sc p ∉ P
  /-- No chain runs in two slots. -/
  inj : ∀ p < a, ∀ q < a, sc p = sc q → p = q

open Classical in
/-- What chunkAt `c` of `x` holds: chunkAt `c` of `X` while the chain is pending
or running, and its final value otherwise. -/
noncomputable def xcur (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn Tn : Nat → Nat) (a : Nat) (P : List Nat) (sc : Nat → Nat) (c : Nat) : List UInt8 :=
  if c ∈ P ∨ ∃ p < a, sc p = c then chunkAt X c else cval stepf X Fn c (Tn c)

/-- Every chunkAt `xcur` gives is 16 bytes. -/
theorem xcur_length (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn Tn : Nat → Nat) (a : Nat) (P : List Nat) (sc : Nat → Nat) (k : Nat)
    (hstep : ∀ c j v, (stepf c j v).length = 16) (hX : X.length = 16 * k) :
    ∀ y ∈ (List.range k).map (xcur stepf X Fn Tn a P sc), y.length = 16 := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  have hc := List.mem_range.mp hc
  unfold xcur
  split_ifs
  · simp [chunkAt]; omega
  · exact cval_length _ _ _ _ _ hstep (by omega)

/-- The bytes of `x` under `xcur`, as a function of the state. -/
noncomputable def xbytes (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn Tn : Nat → Nat) (k a : Nat) (P : List Nat) (sc : Nat → Nat) : List UInt8 :=
  BtcLean.Shrincs.concat ((List.range k).map (xcur stepf X Fn Tn a P sc))

/-- `xbytes` is `16 k` bytes. -/
theorem xbytes_length (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn Tn : Nat → Nat) (k a : Nat) (P : List Nat) (sc : Nat → Nat)
    (hstep : ∀ c j v, (stepf c j v).length = 16) (hX : X.length = 16 * k) :
    (xbytes stepf X Fn Tn k a P sc).length = 16 * k := by
  rw [xbytes, BtcLean.Shrincs.concat_length_of_forall
    (xcur_length stepf X Fn Tn a P sc k hstep hX)]
  simp [Nat.mul_comm]

/-- Chunk `c < k` of `xbytes` is `xcur … c`. -/
theorem xbytes_chunk (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn Tn : Nat → Nat) (k a : Nat) (P : List Nat) (sc : Nat → Nat)
    (hstep : ∀ c j v, (stepf c j v).length = 16) (hX : X.length = 16 * k) (c : Nat)
    (hc : c < k) : chunkAt (xbytes stepf X Fn Tn k a P sc) c = xcur stepf X Fn Tn a P sc c := by
  rw [xbytes, chunk_concat _ (xcur_length stepf X Fn Tn a P sc k hstep hX) c (by simp [hc])]
  simp

/-- Two states whose `xcur` agree away from chunkAt `c`, where the second holds
`S`, have `xbytes` related by overwriting bytes `16 c` to `16 c + 16` with `S`. -/
theorem xbytes_update (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn Tn : Nat → Nat) (k a a' : Nat) (P P' : List Nat) (sc sc' : Nat → Nat)
    (hstep : ∀ c j v, (stepf c j v).length = 16) (hX : X.length = 16 * k) (c : Nat)
    (hc : c < k)
    (hsame : ∀ d < k, d ≠ c → xcur stepf X Fn Tn a' P' sc' d = xcur stepf X Fn Tn a P sc d) :
    (xbytes stepf X Fn Tn k a P sc).take (16 * c) ++ xcur stepf X Fn Tn a' P' sc' c ++
        (xbytes stepf X Fn Tn k a P sc).drop (16 * c + 16) =
      xbytes stepf X Fn Tn k a' P' sc' := by
  rw [xbytes, concat_set_chunk _ (xcur_length stepf X Fn Tn a P sc k hstep hX) c
    (by simp [hc]), xbytes]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split_ifs with hj
  · subst hj; rfl
  · exact (hsame j (by simpa using h2) (Ne.symm hj)).symm

/-- A byte string of `16 k` bytes is the concatenation of its `k` chunks. -/
theorem concat_chunks (k : Nat) (X : List UInt8) (hX : X.length = 16 * k) :
    BtcLean.Shrincs.concat ((List.range k).map (chunkAt X)) = X := by
  induction k generalizing X with
  | zero =>
    rw [Nat.mul_zero, List.length_eq_zero_iff] at hX
    simp [hX, BtcLean.Shrincs.concat]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : chunkAt X ∘ Nat.succ = chunkAt (X.drop 16) := by
      funext c
      simp only [Function.comp, chunkAt, List.drop_drop]
      congr 2
      omega
    rw [e, BtcLean.Shrincs.concat, List.flatten_cons, ← BtcLean.Shrincs.concat,
      ih (X.drop 16) (by simp; omega)]
    simp [chunkAt]

/-- Starting pending chain `c` in a new slot `a < 4` keeps the slot facts, and
leaves every chunkAt of `x` as it was. -/
theorem SlotsOK.fill {k : Nat} {Fn Tn : Nat → Nat} {a c : Nat} {P : List Nat}
    {sc ss : Nat → Nat} (H : SlotsOK k Fn Tn a (c :: P) sc ss) (ha : a < 4) :
    SlotsOK k Fn Tn (a + 1) P (Function.update sc a c) (Function.update ss a (Fn c)) ∧
      ∀ stepf X d, xcur stepf X Fn Tn (a + 1) P (Function.update sc a c) d =
        xcur stepf X Fn Tn a (c :: P) sc d := by
  obtain ⟨_, hnd, hm, hsl, hinj⟩ := H
  have hcP : c ∉ P := (List.nodup_cons.mp hnd).1
  have hc := hm c (by simp)
  refine ⟨⟨by omega, (List.nodup_cons.mp hnd).2, fun d hd => hm d (by simp [hd]), ?_, ?_⟩, ?_⟩
  · intro p hp
    by_cases hpa : p = a
    · subst hpa; simp only [Function.update_self]; exact ⟨hc.1, le_rfl, hc.2, hcP⟩
    · simp only [Function.update_of_ne hpa]
      obtain ⟨h1, h2, h3, h4⟩ := hsl p (by omega)
      exact ⟨h1, h2, h3, fun h => h4 (by simp [h])⟩
  · intro p hp q hq hpq
    by_cases hpa : p = a <;> by_cases hqa : q = a
    · omega
    · subst hpa; rw [Function.update_self, Function.update_of_ne hqa] at hpq
      exact absurd (hpq ▸ (hsl q (by omega)).2.2.2) (by simp)
    · subst hqa; rw [Function.update_self, Function.update_of_ne hpa] at hpq
      exact absurd (hpq.symm ▸ (hsl p (by omega)).2.2.2) (by simp)
    · rw [Function.update_of_ne hpa, Function.update_of_ne hqa] at hpq
      exact hinj p (by omega) q (by omega) hpq
  · intro stepf X d
    unfold xcur
    congr 1
    apply propext
    constructor
    · rintro (h | ⟨p, hp, hpd⟩)
      · exact Or.inl (by simp [h])
      · by_cases hpa : p = a
        · subst hpa; rw [Function.update_self] at hpd; exact Or.inl (by simp [hpd])
        · rw [Function.update_of_ne hpa] at hpd; exact Or.inr ⟨p, by omega, hpd⟩
    · rintro (h | ⟨p, hp, hpd⟩)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr ⟨a, by omega, by rw [Function.update_self, h]⟩
        · exact Or.inl h
      · exact Or.inr ⟨p, by omega, by rw [Function.update_of_ne (by omega)]; exact hpd⟩

/-- Starting pending chain `c` in slot `i < a`, whose chain has just finished,
keeps the slot facts; chunkAt `sc i` of `x` then holds its final value and every
other chunkAt is as it was. -/
theorem SlotsOK.restart {k : Nat} {Fn Tn : Nat → Nat} {a c i : Nat} {P : List Nat}
    {sc ss : Nat → Nat} (H : SlotsOK k Fn Tn a (c :: P) sc ss) (hi : i < a) :
    SlotsOK k Fn Tn a P (Function.update sc i c) (Function.update ss i (Fn c)) ∧
      (∀ stepf X, xcur stepf X Fn Tn a P (Function.update sc i c) (sc i) =
        cval stepf X Fn (sc i) (Tn (sc i))) ∧
      ∀ stepf X d, d ≠ sc i → xcur stepf X Fn Tn a P (Function.update sc i c) d =
        xcur stepf X Fn Tn a (c :: P) sc d := by
  obtain ⟨hle, hnd, hm, hsl, hinj⟩ := H
  have hcP : c ∉ P := (List.nodup_cons.mp hnd).1
  have hc := hm c (by simp)
  have hsi : sc i ∉ c :: P := (hsl i hi).2.2.2
  refine ⟨⟨hle, (List.nodup_cons.mp hnd).2, fun d hd => hm d (by simp [hd]), ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    by_cases hpa : p = i
    · subst hpa; simp only [Function.update_self]; exact ⟨hc.1, le_rfl, hc.2, hcP⟩
    · simp only [Function.update_of_ne hpa]
      obtain ⟨h1, h2, h3, h4⟩ := hsl p hp
      exact ⟨h1, h2, h3, fun h => h4 (by simp [h])⟩
  · intro p hp q hq hpq
    by_cases hpa : p = i <;> by_cases hqa : q = i
    · omega
    · subst hpa; rw [Function.update_self, Function.update_of_ne hqa] at hpq
      exact absurd (hpq ▸ (hsl q hq).2.2.2) (by simp)
    · subst hqa; rw [Function.update_self, Function.update_of_ne hpa] at hpq
      exact absurd (hpq.symm ▸ (hsl p hp).2.2.2) (by simp)
    · rw [Function.update_of_ne hpa, Function.update_of_ne hqa] at hpq
      exact hinj p hp q hq hpq
  · intro stepf X
    unfold xcur
    split_ifs with hcond
    · exfalso
      rcases hcond with h | ⟨p, hp, hpd⟩
      · exact hsi (by simp [h])
      · by_cases hpa : p = i
        · subst hpa; rw [Function.update_self] at hpd; exact hsi (by simp [hpd])
        · rw [Function.update_of_ne hpa] at hpd; exact hpa (hinj p hp i hi hpd)
    · rfl
  · intro stepf X d hd
    unfold xcur
    congr 1
    apply propext
    constructor
    · rintro (h | ⟨p, hp, hpd⟩)
      · exact Or.inl (by simp [h])
      · by_cases hpa : p = i
        · subst hpa; rw [Function.update_self] at hpd; exact Or.inl (by simp [hpd])
        · rw [Function.update_of_ne hpa] at hpd; exact Or.inr ⟨p, hp, hpd⟩
    · rintro (h | ⟨p, hp, hpd⟩)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr ⟨i, hi, by rw [Function.update_self, h]⟩
        · exact Or.inl h
      · refine Or.inr ⟨p, hp, ?_⟩
        rw [Function.update_of_ne]
        · exact hpd
        · rintro rfl; exact hd hpd.symm

/-- With nothing pending, moving the last slot `a - 1` into slot `i < a`,
whose chain has just finished, keeps the slot facts for `a - 1` slots; chunkAt
`sc i` of `x` then holds its final value and every other chunkAt is as it was. -/
theorem SlotsOK.swap {k : Nat} {Fn Tn : Nat → Nat} {a i : Nat}
    {sc ss : Nat → Nat} (H : SlotsOK k Fn Tn a [] sc ss) (hi : i < a) :
    SlotsOK k Fn Tn (a - 1) [] (Function.update sc i (sc (a - 1)))
        (Function.update ss i (ss (a - 1))) ∧
      (∀ stepf X, xcur stepf X Fn Tn (a - 1) [] (Function.update sc i (sc (a - 1))) (sc i) =
        cval stepf X Fn (sc i) (Tn (sc i))) ∧
      ∀ stepf X d, d ≠ sc i →
        xcur stepf X Fn Tn (a - 1) [] (Function.update sc i (sc (a - 1))) d =
          xcur stepf X Fn Tn a [] sc d := by
  obtain ⟨hle, hnd, hm, hsl, hinj⟩ := H
  refine ⟨⟨by omega, hnd, hm, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    by_cases hpa : p = i
    · subst hpa; simp only [Function.update_self]; exact hsl (a - 1) (by omega)
    · simp only [Function.update_of_ne hpa]; exact hsl p (by omega)
  · intro p hp q hq hpq
    by_cases hpa : p = i <;> by_cases hqa : q = i
    · omega
    · subst hpa; rw [Function.update_self, Function.update_of_ne hqa] at hpq
      have := hinj _ (by omega) q (by omega) hpq; omega
    · subst hqa; rw [Function.update_self, Function.update_of_ne hpa] at hpq
      have := hinj p (by omega) _ (by omega) hpq; omega
    · rw [Function.update_of_ne hpa, Function.update_of_ne hqa] at hpq
      exact hinj p (by omega) q (by omega) hpq
  · intro stepf X
    unfold xcur
    split_ifs with hcond
    · exfalso
      rcases hcond with h | ⟨p, hp, hpd⟩
      · simp at h
      · by_cases hpa : p = i
        · subst hpa; rw [Function.update_self] at hpd
          have := hinj _ (by omega) p (by omega) hpd; omega
        · rw [Function.update_of_ne hpa] at hpd; exact hpa (hinj p (by omega) i hi hpd)
    · rfl
  · intro stepf X d hd
    unfold xcur
    congr 1
    apply propext
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨p, hp, hpd⟩
      by_cases hpa : p = i
      · subst hpa; rw [Function.update_self] at hpd; exact ⟨_, by omega, hpd⟩
      · rw [Function.update_of_ne hpa] at hpd; exact ⟨p, by omega, hpd⟩
    · rintro ⟨p, hp, hpd⟩
      by_cases hpa : p = i
      · subst hpa; exact absurd hpd.symm hd
      · by_cases hpl : p = a - 1
        · subst hpl
          refine ⟨i, by omega, by rw [Function.update_self]; exact hpd⟩
        · exact ⟨p, by omega, by rw [Function.update_of_ne hpa]; exact hpd⟩

/-- Advancing slot `i < a` by a step, short of its end, keeps the slot facts. -/
theorem SlotsOK.advance {k : Nat} {Fn Tn : Nat → Nat} {a i : Nat} {P : List Nat}
    {sc ss : Nat → Nat} (H : SlotsOK k Fn Tn a P sc ss) (hi : i < a)
    (hlt : ss i + 1 < Tn (sc i)) :
    SlotsOK k Fn Tn a P sc (Function.update ss i (ss i + 1)) := by
  obtain ⟨hle, hnd, hm, hsl, hinj⟩ := H
  refine ⟨hle, hnd, hm, ?_, hinj⟩
  intro p hp
  by_cases hpa : p = i
  · subst hpa; simp only [Function.update_self]
    obtain ⟨h1, h2, _, h4⟩ := hsl p hp
    exact ⟨h1, by omega, hlt, h4⟩
  · simp only [Function.update_of_ne hpa]; exact hsl p hp

/-- Advancing a lane's tail: writing the big-endian step `w` at byte 2 of
`laneTail c s v`, then the 16-byte node `v'` at byte 6, gives
`laneTail c w v'`. -/
theorem laneTail_advance (c s w : Nat) (v v' : List UInt8) (hv : v.length = 16)
    (hv' : v'.length = 16) :
    ((ShrincsLanes.laneTail c s v).take 2 ++ ofU8 (BtcLean.Shrincs.toBytesBE 4 w) ++
          (ShrincsLanes.laneTail c s v).drop (2 + 4)).take 6 ++ ofU8 v' ++
        ((ShrincsLanes.laneTail c s v).take 2 ++ ofU8 (BtcLean.Shrincs.toBytesBE 4 w) ++
          (ShrincsLanes.laneTail c s v).drop (2 + 4)).drop (6 + 16) =
      ShrincsLanes.laneTail c w v' := by
  simp only [ShrincsLanes.laneTail, ofU8, List.map_append, List.append_assoc]
  generalize hA : List.map UInt8.toBitVec (BtcLean.Shrincs.toBytesBE 2 c) = A
  generalize hS : List.map UInt8.toBitVec (BtcLean.Shrincs.toBytesBE 4 s) = S
  generalize hW : List.map UInt8.toBitVec (BtcLean.Shrincs.toBytesBE 4 w) = W
  generalize hV : List.map UInt8.toBitVec v = V
  generalize hV' : List.map UInt8.toBitVec v' = V'
  have lA : A.length = 2 := by rw [← hA]; simp
  have lS : S.length = 4 := by rw [← hS]; simp
  have lW : W.length = 4 := by rw [← hW]; simp
  have lV : V.length = 16 := by rw [← hV]; simp [hv]
  have lV' : V'.length = 16 := by rw [← hV']; simp [hv']
  simp [List.take_append, List.drop_append, lA, lS, lW, lV, List.take_of_length_le,
    List.drop_of_length_le]

/-- Cutting a list at `n` and `n + 16` and joining the three parts gives it
back. -/
theorem take_window_drop {α : Type} (B : List α) (n : Nat) :
    B.take n ++ (B.drop n).take 16 ++ B.drop (n + 16) = B := by
  rw [List.append_assoc, show B.drop (n + 16) = (B.drop n).drop 16 by
    rw [List.drop_drop, Nat.add_comm], List.take_append_drop, List.take_append_drop]

/-- Chunk `c` of `xcur` for a pending chain `c` is chunkAt `c` of `X`. -/
theorem xcur_pending (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn Tn : Nat → Nat) (a : Nat) (P : List Nat) (sc : Nat → Nat) (c : Nat) (hc : c ∈ P) :
    xcur stepf X Fn Tn a P sc c = chunkAt X c := by
  unfold xcur
  split_ifs with h
  · rfl
  · exact absurd (Or.inl hc) h

/-- Chunk `c` of `xcur` for a chain `c` held in slot `p < a` is chunk `c` of
`X`. -/
theorem xcur_slot (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8)
    (Fn Tn : Nat → Nat) (a : Nat) (P : List Nat) (sc : Nat → Nat) (p : Nat) (hp : p < a) :
    xcur stepf X Fn Tn a P sc (sc p) = chunkAt X (sc p) := by
  unfold xcur
  split_ifs with h
  · rfl
  · exact absurd (Or.inr ⟨p, hp, rfl⟩) h

/-- The Go offset `int(uint8(c)) * 16` of chain `c < 256` is `16 c`. -/
theorem chunkOffset (c : Nat) (hc : c < 256) :
    W64 (uint.Z (BitVec.ofNat 8 c : w8)) * W64 16 = W64 ((16 * c : Nat) : Int) := by
  have : uint.Z (BitVec.ofNat 8 c : w8) = (c : Int) := by
    simp only [uint.Z, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [W64, BitVec.toNat_mul, BitVec.toNat_ofInt]
  push_cast
  omega

/-- The signed value of `16 c` for `c < 256` is `16 c`. -/
theorem chunkOffset_sint (c : Nat) (hc : c < 256) :
    sint.Z (W64 ((16 * c : Nat) : Int)) = ((16 * c : Nat) : Int) := by
  have : ((16 * c : Nat) : Int) < 2 ^ 63 := by omega
  word

/-- Mapping `ofU8` over a window overwrite is the window overwrite of the
mapped lists. -/
theorem ofU8_window (B S : List UInt8) (lo hi : Nat) :
    ofU8 (B.take lo ++ S ++ B.drop hi) = (ofU8 B).take lo ++ ofU8 S ++ (ofU8 B).drop hi := by
  simp [ofU8, List.map_take, List.map_drop]

end ChainsModel

open ChainsModel

section LaneInstances
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [lane.TypeAssumptions]

/-- Points-to for the local `lane` struct of `chains`, field by field, as
Goose's proofgen states it for the package's other structs. -/
noncomputable instance instTypedPointstoLane : TypedPointsto (GF := GF) lane where
  typedPointstoDef l v dq := iprop(
    "chain" ∷ typedPointsto (structFieldRef lane go!"chain" l) v.chain' dq ∗
    "step" ∷ typedPointsto (structFieldRef lane go!"step" l) v.step' dq ∗
    "stop" ∷ typedPointsto (structFieldRef lane go!"stop" l) v.stop' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- `lane` values are typed at `lane.underlying`. -/
noncomputable instance instIntoValTypedUnderlyingLane :
    IntoValTypedUnderlying (GF := GF) lane lane.underlying := by
  solve_into_val_typed_struct

/-- Loading `chain` through a `lane` points-to. -/
noncomputable instance instAccessStrictLaneLoadChain (l : Loc) (v : lane) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef lane go!"chain" l) v.chain' dq)
      (typedPointsto (structFieldRef lane go!"chain" l) v.chain' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Loading `step` through a `lane` points-to. -/
noncomputable instance instAccessStrictLaneLoadStep (l : Loc) (v : lane) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef lane go!"step" l) v.step' dq)
      (typedPointsto (structFieldRef lane go!"step" l) v.step' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

/-- Storing `step` through a `lane` points-to. -/
noncomputable instance instAccessStrictLaneStoreStep (l : Loc) (v : lane) (step' : w32) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef lane go!"step" l) v.step' (DFrac.own 1))
      (typedPointsto (structFieldRef lane go!"step" l) step' (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with step' := step' } : lane) (DFrac.own 1)) := by
  solve_pointsto_access_struct

/-- Loading `stop` through a `lane` points-to. -/
noncomputable instance instAccessStrictLaneLoadStop (l : Loc) (v : lane) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef lane go!"stop" l) v.stop' dq)
      (typedPointsto (structFieldRef lane go!"stop" l) v.stop' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

end LaneInstances

section Helpers
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Go's slice-to-array-pointer conversion `(*node)(s)`.** Converting a byte
slice of at least 16 elements to `*node` returns the slice's pointer, Go's rule
when the slice is long enough. -/
def SliceToNodePtrContract : Prop :=
  ∀ (s : GoSlice), 16 ≤ sint.Z s.len →
    {{ (True : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte)
        (go.GoType.PointerType node.ty)))) (Val #s))
    {{ RET #s.ptr; True }}

/-- The running array `rs`, the lane tails `tl` and the outputs `ol` agree
with the slots: each list has four entries, and slot `p < a` holds the lane
of chain `sc p` at step `ss p` stopping at `T[sc p]`, with the tail
`laneTail (sc p) (ss p) v` for the chain's value `v` at that step. -/
def LanesOK (stepf : Nat → Nat → List UInt8 → List UInt8) (X : List UInt8) (Fn : Nat → Nat)
    (T : List w32) (a : Nat) (sc ss : Nat → Nat) (rs : List lane) (tl : List (GoArray w8 48))
    (ol : List node) : Prop :=
  rs.length = 4 ∧ tl.length = 4 ∧ ol.length = 4 ∧
    (∀ p < a, rs[p]? = some (lane.mk (BitVec.ofNat 8 (sc p)) (BitVec.ofNat 32 (ss p))
      (T.getD (sc p) 0))) ∧
    (∀ p < a, tl[p]? = some (array.mk 48
      (ShrincsLanes.laneTail (sc p) (ss p) (cval stepf X Fn (sc p) (ss p)))))

/-- A hasher points-to splits into its `lanes` field and a wand that takes any
lanes back to the hasher with those lanes. -/
theorem hasher_lanes_acc (K : ShrincsCode) (KS : Sha256Code) (t : Loc) (v : hasher) :
    (t ↦ v : IProp GF) ⊢ t.[hasher, go!"lanes"] ↦ v.lanes' ∗
      ∀ lv : lanes, t.[hasher, go!"lanes"] ↦ lv -∗ t ↦ { v with lanes' := lv } := by
  have := K.hasher_type; have := KS.hash_type; have := K.binaryUnmarshaler_type
  have := K.node_type; have := K.binaryAppender_type; have := K.lanes_type
  iintro Ht
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  icases typedPointsto_split _ _ _ $$ Ht with Ht
  simp only [TypedPointsto.typedPointstoDef]
  icases Ht with ⟨w, restore, save, midstate, buf, state, chaining, lanes, -⟩
  iframe lanes
  iintro %lv Hl
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- A lanes points-to splits into its three fields and a wand that takes any
three fields back to the lanes. -/
theorem lanes_acc (K : ShrincsCode) (l : Loc) (lv : lanes) :
    (l ↦ lv : IProp GF) ⊢ l.[lanes, go!"head"] ↦ lv.head' ∗ l.[lanes, go!"tail"] ↦ lv.tail' ∗
      l.[lanes, go!"out"] ↦ lv.out' ∗
      ∀ hd tl ou, l.[lanes, go!"head"] ↦ hd -∗ l.[lanes, go!"tail"] ↦ tl -∗
        l.[lanes, go!"out"] ↦ ou -∗ l ↦ lanes.mk hd tl ou := by
  have := K.lanes_type; have := K.node_type
  iintro Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨head, tail, out, -⟩
  iframe head tail out
  iintro %hd %tl %ou Hh Ht Ho
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- A slice of 16 elements is a 16-element array at its pointer, with its
length 16 and within its capacity. -/
theorem ownSlice_array16 (s : GoSlice) (vs : List w8) (hvs : vs.length = 16) :
    (s ↦* vs : IProp GF) ⊣⊢
      typedPointsto s.ptr (array.mk 16 vs : GoArray w8 16) (DFrac.own 1) ∗
        ⌜sint.Z s.len = 16 ∧ sint.Z s.len ≤ sint.Z s.cap⌝ := by
  rw [ownSlice_unseal]
  unfold ownSliceDef
  constructor
  · iintro (%H | ⟨H, %Hc⟩)
    · exfalso
      rw [H.2] at hvs
      simp at hvs
    · ihave %Hl := array_len _ _ _ _ $$ H
      have h16 : sint.Z s.len = 16 := by omega
      ihave H := (array_cast _ h16 _ _).1 $$ H
      iframe H
      ipureintro
      exact ⟨h16, Hc⟩
  · iintro ⟨H, %Hl, %Hc⟩
    iright
    ihave H := (array_cast _ Hl.symm _ _).1 $$ H
    iframe H
    ipureintro
    exact Hc

/-- A byte slice holding `B` lends the 16 bytes from `lo`, with
`lo + 16 ≤ |B|`, as an array at its element `lo`; giving back any 16 bytes
`S` there returns the slice with bytes `lo` to `lo + 16` replaced by `S`. -/
theorem slice_chunk_acc (x : GoSlice) (B : List w8) (lo : Nat) (hB : lo + 16 ≤ B.length) :
    (x ↦* B : IProp GF) ⊢
      typedPointsto (sliceIndexRef w8 (lo : Int) x)
          (array.mk 16 ((B.drop lo).take 16) : GoArray w8 16) (DFrac.own 1) ∗
        ∀ S : List w8, ⌜S.length = 16⌝ -∗
          typedPointsto (sliceIndexRef w8 (lo : Int) x) (array.mk 16 S : GoArray w8 16)
            (DFrac.own 1) -∗
          x ↦* (B.take lo ++ S ++ B.drop (lo + 16)) := by
  iintro Hx
  ihave %Hlen := ownSlice_len _ _ _ $$ Hx
  have hBx : (B.length : Int) = sint.Z x.len := by
    have h1 : B.length = (sint.Z x.len).toNat := Hlen.1
    have h2 := Hlen.2
    omega
  have hxb : sint.Z x.len < 2 ^ 63 := by
    have := x.len.toInt_lt; simp only [sint.Z]; omega
  have hlo : sint.Z (W64 (lo : Int)) = (lo : Int) := by
    have : (lo : Int) < 2 ^ 63 := by omega
    word
  have hhi : sint.Z (W64 ((lo + 16 : Nat) : Int)) = ((lo + 16 : Nat) : Int) := by
    have : ((lo + 16 : Nat) : Int) < 2 ^ 63 := by omega
    word
  have hl1 : sint.nat (W64 (lo : Int)) = lo := by simp only [sint.nat, hlo]; omega
  have hl2 : sint.nat (W64 ((lo + 16 : Nat) : Int)) = lo + 16 := by
    simp only [sint.nat, hhi]; omega
  have hb : 0 ≤ sint.Z (W64 (lo : Int)) ∧ sint.Z (W64 (lo : Int)) ≤
      sint.Z (W64 ((lo + 16 : Nat) : Int)) ∧ sint.Z (W64 ((lo + 16 : Nat) : Int)) ≤
      sint.Z x.len := by rw [hlo, hhi]; omega
  have e := ownSlice_slice (V := w8) (GF := GF) (W64 (lo : Int)) (W64 ((lo + 16 : Nat) : Int))
    x (DFrac.own 1) B hb
  rw [hl1, hl2] at e
  icases e.1 $$ Hx with ⟨Hpre, Hmid, Hsuf⟩
  have hsub : subslice lo (lo + 16) B = (B.drop lo).take 16 := by
    simp only [subslice, List.drop_take]
    rw [show lo + 16 - lo = 16 by omega]
  rw [hsub]
  have hptr : (slice.slice x w8 (W64 (lo : Int)) (W64 ((lo + 16 : Nat) : Int))).ptr =
      sliceIndexRef w8 (lo : Int) x := by
    simp only [slice.slice, hlo]
  icases (ownSlice_array16 _ _ (by simp; omega)).1 $$ Hmid with ⟨Hmid, %Hm⟩
  rw [hptr]
  iframe Hmid
  iintro %S %HS HS
  have e2 := ownSlice_slice (V := w8) (GF := GF) (W64 (lo : Int)) (W64 ((lo + 16 : Nat) : Int))
    x (DFrac.own 1) (B.take lo ++ S ++ B.drop (lo + 16)) hb
  rw [hl1, hl2] at e2
  iapply e2.2
  have t1 : (B.take lo ++ S ++ B.drop (lo + 16)).take lo = B.take lo := by
    rw [List.append_assoc, List.take_left' (by simp; omega)]
  have t2 : subslice lo (lo + 16) (B.take lo ++ S ++ B.drop (lo + 16)) = S := by
    simp only [subslice, List.drop_take]
    rw [show lo + 16 - lo = 16 by omega, List.append_assoc, List.drop_left' (by simp; omega),
      List.take_left' HS]
  have t3 : (B.take lo ++ S ++ B.drop (lo + 16)).drop (lo + 16) = B.drop (lo + 16) := by
    rw [List.drop_left' (by simp [HS]; omega)]
  rw [t1, t2, t3]
  iframe Hpre Hsuf
  iapply (ownSlice_array16 _ _ HS).2
  rw [hptr]
  iframe HS
  ipureintro
  exact Hm

/-- `copy(x[lo:], a[:])` for a byte slice `x` holding `B` with
`lo + 16 ≤ |B|` and a 16-byte array `a` holding `S` overwrites bytes `lo` to
`lo + 16` of `x` with `S` and gives the array back. -/
theorem wpCopyChunkInto (x : GoSlice) (B : List w8) (lo : Nat) (hB : lo + 16 ≤ B.length)
    (a : Loc) (S : List w8) (dq : DFrac) (hS : S.length = 16) :
    {{ (x ↦* B ∗ a ↦{dq} (array.mk 16 S : GoArray w8 16) : IProp GF) }}
      (App (App (Val #(functions go.copy [go.byte.SliceType]))
        (Val #(slice.slice x w8 (W64 (lo : Int)) x.len)))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) a)
          (W64 16 - W64 0) (W64 16 - W64 0))))
    {{ (r : w64), RET #r; x ↦* (B.take lo ++ S ++ B.drop (lo + 16)) ∗
        a ↦{dq} (array.mk 16 S : GoArray w8 16) }} := by
  iintro %Φ ⟨Hx, Ha⟩ HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hx
  have hBx : (B.length : Int) = sint.Z x.len := by
    have h1 : B.length = (sint.Z x.len).toNat := Hlen.1
    have h2 := Hlen.2
    omega
  have hlo : sint.Z (W64 (lo : Int)) = (lo : Int) := by
    have hxb : sint.Z x.len < 2 ^ 63 := by
      have := x.len.toInt_lt; simp only [sint.Z]; omega
    have : (lo : Int) < 2 ^ 63 := by omega
    word
  have hl1 : sint.nat (W64 (lo : Int)) = lo := by simp only [sint.nat, hlo]; omega
  have hlx : sint.nat x.len = B.length := Hlen.1.symm
  have hb : 0 ≤ sint.Z (W64 (lo : Int)) ∧ sint.Z (W64 (lo : Int)) ≤ sint.Z x.len ∧
      sint.Z x.len ≤ sint.Z x.len := by rw [hlo]; omega
  have e := ownSlice_slice (V := w8) (GF := GF) (W64 (lo : Int)) x.len x (DFrac.own 1) B hb
  rw [hl1, hlx] at e
  icases e.1 $$ Hx with ⟨Hpre, Hmid, Hsuf⟩
  have ws := array_window (V := w8) (GF := GF) a 16 0 16 S dq (by omega) le_rfl (by omega)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at ws
  icases ws $$ Ha with ⟨Hs, Hsw⟩
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  wp_apply wp_slice_copy_int (V := w8) _ _ _ _ _ $$ [Hmid Hs] as %r ⟨%Hr, Hmid, Hs⟩
  · iframe
  have h2 : (S.drop 0).take (16 - 0) = S := by simp [List.take_of_length_le, hS]
  rw [h2]
  have hsub : subslice lo B.length B = B.drop lo := by
    simp only [subslice, List.drop_take]
    rw [List.take_of_length_le (by simp)]
  have hm : List.take (subslice lo B.length B).length S ++
      List.drop S.length (subslice lo B.length B) = S ++ B.drop (lo + 16) := by
    rw [hsub, hS, List.length_drop, List.take_of_length_le (by omega), List.drop_drop,
      Nat.add_comm]
  rw [hm]
  ihave Ha := Hsw $$ %_ %(by simp [hS]) Hs
  rw [show List.take 0 S ++ S ++ List.drop 16 S = S by
    rw [List.drop_of_length_le (by omega)]; simp]
  have e2 := ownSlice_slice (V := w8) (GF := GF) (W64 (lo : Int)) x.len x (DFrac.own 1)
    (B.take lo ++ S ++ B.drop (lo + 16)) hb
  have hlen' : (B.take lo ++ S ++ B.drop (lo + 16)).length = B.length := by
    simp [hS]; omega
  rw [hl1, hlx] at e2
  have t1 : (B.take lo ++ S ++ B.drop (lo + 16)).take lo = B.take lo := by
    rw [List.append_assoc, List.take_left' (by simp; omega)]
  have t2 : subslice lo B.length (B.take lo ++ S ++ B.drop (lo + 16)) =
      S ++ B.drop (lo + 16) := by
    simp only [subslice, List.drop_take]
    rw [List.take_of_length_le (by simp [hS]; omega), List.append_assoc,
      List.drop_left' (by simp; omega)]
  have t3 : (B.take lo ++ S ++ B.drop (lo + 16)).drop B.length = B.drop B.length := by
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
  rw [t1, t2, t3] at e2
  ihave Hx := e2.2 $$ [Hpre Hmid Hsuf]
  · iframe
  iapply HΦ
  iframe

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- After `compress(a)` on lanes whose slots satisfy `SlotsOK` and `LanesOK`,
with the head set from `pack layer idx ty w1 0 0` and `pre = pk_seed ‖ 0^48`,
there are four outputs and output `p < a` is the value of chain `sc p` one step
past `ss p`. -/
theorem compressOuts_slots (pkSeed : List UInt8) (hpk : pkSeed.length = 16)
    (layer idx ty w1 : Nat) (adr : Nat → Nat → BtcLean.Shrincs.Address)
    (hadr : ∀ c j, (adr c j).toBytes = BtcLean.Shrincs.Address.pack layer idx ty w1 c j)
    (X : List UInt8) (Fn Tn : Nat → Nat) (T : List w32) (k a : Nat) (P : List Nat)
    (sc ss : Nat → Nat) (rs : List lane) (tl : List (GoArray w8 48)) (ol : List node)
    (hk : k ≤ 35) (hX : X.length = 16 * k)
    (Hs : SlotsOK k Fn Tn a P sc ss)
    (Hl : LanesOK (fun c j v => BtcLean.Shrincs.hashF pkSeed (adr c j) v) X Fn T a sc ss rs tl
      ol) :
    (compressOuts (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48))
        (lanes.mk (array.mk 16 ((ofU8 (BtcLean.Shrincs.Address.pack layer idx ty w1 0 0)).take
          16)) (array.mk 4 tl) (array.mk 4 ol)) a).length = 4 ∧
      ∀ p < a, (compressOuts (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48))
        (lanes.mk (array.mk 16 ((ofU8 (BtcLean.Shrincs.Address.pack layer idx ty w1 0 0)).take
          16)) (array.mk 4 tl) (array.mk 4 ol)) a)[p]? =
        some (array.mk 16 (ofU8 (cval (fun c j v => BtcLean.Shrincs.hashF pkSeed (adr c j) v) X Fn
          (sc p) (ss p + 1)))) := by
  obtain ⟨hrl, htl, hol, -, hts⟩ := Hl
  have ha := Hs.le4
  refine ⟨by simp [compressOuts, htl, hol]; omega, fun p hp => ?_⟩
  obtain ⟨hsk, hfs, -, -⟩ := Hs.slot p hp
  have hlen : p < (compressOuts (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48))
      (lanes.mk (array.mk 16 ((ofU8 (BtcLean.Shrincs.Address.pack layer idx ty w1 0 0)).take
        16)) (array.mk 4 tl) (array.mk 4 ol)) a).length := by
    simp [compressOuts, htl, hol]; omega
  rw [List.getElem?_eq_getElem hlen, compressOuts_getElem _ _ a p hp (by simp [htl]; omega)]
  have htp := hts p hp
  rw [List.getElem?_eq_getElem (by omega)] at htp
  simp only [Option.some.injEq] at htp
  simp only [htp, ofU8, ← List.map_take]
  congr 1
  have := compressLane_hashF pkSeed hpk layer idx ty w1 (sc p) (ss p)
    (cval (fun c j v => BtcLean.Shrincs.hashF pkSeed (adr c j) v) X Fn (sc p) (ss p))
    (by omega) (cval_length _ _ _ _ _ (by simp) (by omega)) (adr (sc p) (ss p)) (hadr _ _)
  simp only [ofU8] at this
  rw [cval_succ _ _ _ _ _ hfs]
  exact congrArg (array.mk 16) this

end Helpers

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

set_option maxHeartbeats 4000000 in
-- The three nested loops and the inlined `start` closure make one long proof.
set_option linter.unusedTactic false in
-- `irename` clears the inaccessible `"_" ∷ True` hypotheses `iStructNamed`
-- leaves; the linter reports it as doing nothing.
/-- Running `h.chains(adrs, x, from, to)` on a hasher for `pkSeed`, with
`adrs` holding `pack layer idx ty w1 0 0`, `x` holding `k ≤ 35` 16-byte
chunks `X`, and step slices with `from[c] ≤ to[c] ≤ 15`, leaves `x` holding,
for each `c < k`, the `to[c] - from[c]` `hashF` steps from chunk `c` starting
at step `from[c]`, step `j` keyed by `adr c j`; the hasher, the address and
both step slices are given back. -/
theorem wpChains (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) [lane.TypeAssumptions]
    (HP : SliceToNodePtrContract (GF := GF))
    (t : Loc) (pkSeed : List UInt8) (adrs : Loc) (layer idx ty w1 : Nat) (da : DFrac)
    (adr : Nat → Nat → BtcLean.Shrincs.Address)
    (hadr : ∀ c j, (adr c j).toBytes = BtcLean.Shrincs.Address.pack layer idx ty w1 c j)
    (x : GoSlice) (X : List UInt8) (fr : GoSlice) (F : List w32) (df : DFrac)
    (tos : GoSlice) (T : List w32) (dt : DFrac) (k : Nat)
    (hk : k ≤ 35) (hX : X.length = 16 * k) (hF : F.length = k) (hT : T.length = k)
    (hFT : ∀ c < k, (F.getD c 0).toNat ≤ (T.getD c 0).toNat ∧ (T.getD c 0).toNat ≤ 15) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 (BtcLean.Shrincs.Address.pack layer idx ty w1 0 0)) :
          GoArray w8 22) ∗
        x ↦* ofU8 X ∗ fr ↦*{df} F ∗ tos ↦*{dt} T : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"chains"))
        (Val #adrs)) (Val #x)) (Val #fr)) (Val #tos))
    {{ RET #(); hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 (BtcLean.Shrincs.Address.pack layer idx ty w1 0 0)) :
          GoArray w8 22) ∗
        x ↦* ofU8 (BtcLean.Shrincs.concat ((List.range k).map fun c =>
          BtcLean.Shrincs.chainSteps (fun j v => BtcLean.Shrincs.hashF pkSeed (adr c j) v)
            (BtcLean.Shrincs.slice X (16 * c) (16 * c + 16)) (F.getD c 0).toNat
            ((T.getD c 0).toNat - (F.getD c 0).toNat))) ∗
        fr ↦*{df} F ∗ tos ↦*{dt} T }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.lanes_type
  have := K.bigEndian_type
  set st : Nat → Nat := fun c => (T.getD c 0).toNat - (F.getD c 0).toNat with hst
  have KS := H.sha
  iintro %Φ ⟨#Hpkg, ⟨%v, %ii, %bs, Hhv, %Hdf, Hdig, %Hms, %Hpk⟩, Ha, Hx, Hf, Ht⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  rename_i ip0
  irename : (ip0 ↦ (_ : w64)) => Hi0
  irename : (to_ptr ↦ (_ : GoSlice)) => Hto
  irename : (from_ptr ↦ (_ : GoSlice)) => Hfrom
  ihave %Hfl := ownSlice_len $$ Hf
  ihave %Htl := ownSlice_len $$ Ht
  have hfl : sint.Z fr.len = k := by
    have h1 : k = (sint.Z fr.len).toNat := hF ▸ Hfl.1
    have := Hfl.2; omega
  have htl : sint.Z tos.len = k := by
    have h1 : k = (sint.Z tos.len).toNat := hT ▸ Htl.1
    have := Htl.2; omega
  ihave IH : iprop(∃ (j : w64) (j0 : w64),
      "ri" ∷ i_ptr ↦ j ∗ "i0" ∷ ip0 ↦ j0 ∗
      "first" ∷ first_ptr ↦ (array.mk 16 (firsts st (sint.Z j).toNat) : GoArray w8 16) ∗
      "next" ∷ next_ptr ↦ (array.mk 36 (nexts st (sint.Z j).toNat) : GoArray w8 36) ∗
      "Hf" ∷ fr ↦*{df} F ∗ "Ht" ∷ tos ↦*{dt} T ∗ "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ k⌝)
      $$ [i Hi0 first next Hf Ht]
  · iexists W64 0, zero_val w64
    have e1 : (zero_val (GoArray w8 16) : GoArray w8 16) = array.mk 16 (firsts st 0) := by
      simp only [firsts, lastWith, chainLink]; rfl
    have e2 : (zero_val (GoArray w8 36) : GoArray w8 36) = array.mk 36 (nexts st 0) := by
      simp only [nexts]
      rfl
    rw [show sint.Z (W64 0) = 0 from rfl, show (0 : Int).toNat = 0 from rfl, ← e1, ← e2]
    iframe
    ipureintro
    exact ⟨by decide, by simp⟩
  wp_for IH
  by_cases hlt : sint.Z j < sint.Z fr.len
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    obtain ⟨Hj0, Hjk⟩ := Hj
    set b := (sint.Z j).toNat with hb
    have hjb : sint.Z j = (b : Int) := by omega
    have hbk : b < k := by omega
    have hcond : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z fr.len := ⟨Hj0, hlt⟩
    wp_auto
    simp only [hcond]
    wp_apply wp_load_slice_index (t := go.uint32) fr (sint.Z j) F df (F[b]'(by omega)) Hj0
      $$ [Hf] as Hf
    · iframe; ipureintro; rw [← hb]; exact List.getElem?_eq_getElem _
    have hcondT : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z tos.len := ⟨Hj0, by omega⟩
    simp only [hcondT]
    wp_apply wp_load_slice_index (t := go.uint32) tos (sint.Z j) T dt (T[b]'(by omega)) Hj0
      $$ [Ht] as Ht
    · iframe; ipureintro; rw [← hb]; exact List.getElem?_eq_getElem _
    simp only [hcond]
    wp_apply wp_load_slice_index (t := go.uint32) fr (sint.Z j) F df (F[b]'(by omega)) Hj0
      $$ [Hf] as Hf
    · iframe; ipureintro; rw [← hb]; exact List.getElem?_eq_getElem _
    obtain ⟨hFTb, hT15⟩ := hFT b hbk
    simp only [List.getD_eq_getElem _ _ (show b < T.length by omega),
      List.getD_eq_getElem _ _ (show b < F.length by omega)] at hFTb hT15
    have hstb : st b = (T[b]'(by omega)).toNat - (F[b]'(by omega)).toNat := by
      simp only [hst, List.getD_eq_getElem _ _ (show b < T.length by omega),
        List.getD_eq_getElem _ _ (show b < F.length by omega)]
    have hsub : (T[b]'(by omega) - F[b]'(by omega)).toNat = st b := by
      rw [hstb, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hFTb)]
    have hsz : sint.Z (W64 (uint.Z (T[b]'(by omega) - F[b]'(by omega)))) =
        ((st b : Nat) : Int) := by
      rw [show uint.Z (T[b]'(by omega) - F[b]'(by omega)) = ((st b : Nat) : Int) by
        simp only [uint.Z, hsub]]
      have : st b < 16 := by omega
      simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
    rw [hsz]
    simp only [show (0 : Int) ≤ ((st b : Nat) : Int) ∧ ((st b : Nat) : Int) < 16 by omega,
      _root_.and_self, ↓reduceIte]
    wp_apply crypto.sha1.wp_load_array_elem (t := go.uint8) first_ptr 16 (firsts st b) (st b)
      (chainLink (lastWith st b (st b))) (by simp [firsts, show st b < 16 by omega])
      $$ [first] as first
    · iframe
    have hj1 : sint.Z (j + W64 1) = ((b + 1 : Nat) : Int) := by
      have : sint.Z (j + W64 1) = sint.Z j + 1 := by word
      omega
    rw [hj1]
    simp only [show (0 : Int) ≤ ((b + 1 : Nat) : Int) ∧ ((b + 1 : Nat) : Int) < 36 by omega,
      _root_.and_self, ↓reduceIte]
    wp_apply crypto.sha1.wp_store_array_elem (t := go.uint8) next_ptr 36 (nexts st b) (b + 1)
      (by simp [nexts]; omega) _ $$ [next] as next
    · iframe
    rw [hsz, hj1]
    simp only [show (0 : Int) ≤ ((st b : Nat) : Int) ∧ ((st b : Nat) : Int) < 16 by omega,
      _root_.and_self, ↓reduceIte]
    wp_apply crypto.sha1.wp_store_array_elem (t := go.uint8) first_ptr 16 (firsts st b) (st b)
      (by simp [firsts]; omega) _ $$ [first] as first
    · iframe
    rw [show (W8 ((b + 1 : Nat) : Int) : w8) = chainLink (some b) by
      simp only [chainLink, W8]; rw [← BitVec.ofInt_natCast], firsts_succ st b,
      nexts_succ st b (by omega)]
    wp_for_post
    iframe
    iexists j + W64 1, j
    have hjb1 : (sint.Z (j + W64 1)).toNat = b + 1 := by omega
    rw [hjb1]
    iframe
    ipureintro
    omega
  · have hft : ((#false : val) = #true) = False :=
      eq_false (fun h => Bool.false_ne_true (go.intoVal_inj h))
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hjk : (sint.Z j).toNat = k := by omega
    rw [hjk]
    ihave Hord := array_emptySlice (GF := GF) order_ptr 35 (by norm_num) _ $$ order
    icases Hord with ⟨Hsl, Hcap⟩
    rw [show sint.Z (W64 0) = 0 from rfl]
    ihave IB : iprop(∃ (sv : w64) (sl : GoSlice) (P : List Nat),
        "steps" ∷ steps_ptr ↦ sv ∗ "todo" ∷ todo_ptr ↦ sl ∗
        "Hsl" ∷ sl ↦* P.map (BitVec.ofNat 8) ∗ "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
        "%HP" ∷ ⌜0 ≤ sint.Z sv ∧ sint.Z sv ≤ 15 ∧ P.Nodup ∧
          ∀ c, c ∈ P ↔ c < k ∧ (sint.Z sv).toNat < st c⌝) $$ [steps todo Hsl Hcap]
    · iexists W64 16 - W64 1,
        slice.mk (arrayIndexRef w8 0 order_ptr) (W64 0 - W64 0) (W64 35 - W64 0), []
      simp only [List.map_nil]
      iframe
      ipureintro
      refine ⟨by decide, by decide, List.nodup_nil, fun c => ?_⟩
      simp only [List.not_mem_nil, false_iff, not_and, not_lt]
      intro hc
      have := hFT c hc
      rw [show sint.Z (W64 16 - W64 1) = 15 from rfl]
      simp only [hst]; omega
    wp_for IB
    obtain ⟨Hs0, Hs15, HPnd, HPm⟩ := HP
    by_cases hs : sint.Z (W64 0) < sint.Z sv
    · simp only [hs, _root_.decide_true, ↓reduceIte]
      rw [show sint.Z (W64 0) = 0 from rfl] at hs
      wp_auto
      set sN := (sint.Z sv).toNat with hsN
      have hsz : sint.Z sv = (sN : Int) := by omega
      rw [hsz]
      simp only [show (0 : Int) ≤ (sN : Int) ∧ (sN : Int) < 16 by omega, _root_.and_self,
        ↓reduceIte]
      wp_apply crypto.sha1.wp_load_array_elem (t := go.uint8) first_ptr 16 (firsts st k) sN
        (chainLink (lastWith st k sN)) (by simp [firsts, show sN < 16 by omega]) $$ [first]
        as first
      · iframe
      ihave IC : iprop(∃ (cv : w8) (sl : GoSlice) (P : List Nat) (bnd : Nat),
          "c" ∷ c_ptr ↦ cv ∗ "todo" ∷ todo_ptr ↦ sl ∗
          "Hsl" ∷ sl ↦* P.map (BitVec.ofNat 8) ∗ "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
          "%HQ" ∷ ⌜bnd ≤ k ∧ cv = chainLink (lastWith st bnd sN) ∧ P.Nodup ∧
            ∀ c, c ∈ P ↔ c < k ∧ (sN < st c ∨ (st c = sN ∧ bnd ≤ c))⌝) $$ [c todo Hsl Hcap]
      · iexists _, _, P, k
        iframe
        ipureintro
        refine ⟨le_rfl, rfl, HPnd, fun c => ?_⟩
        rw [HPm c]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
        · rintro ⟨h1, h2 | ⟨_, h3⟩⟩
          · exact ⟨h1, h2⟩
          · omega
      wp_for IC
      obtain ⟨Hbk, Hcv, HQnd, HQm⟩ := HQ
      cases hlw : lastWith st bnd sN with
      | some c0 =>
        obtain ⟨hc0b, hc0s, hc0max⟩ := lastWith_some hlw
        rw [hlw] at Hcv
        have hne : (cv = W8 0) = False := by
          apply eq_false; intro h; rw [Hcv] at h
          have := congrArg BitVec.toNat h
          simp [chainLink] at this; omega
        simp only [hne, decide_false, Bool.not_false, _root_.decide_true, ↓reduceIte]
        wp_auto
        wp_apply wp_slice_literal (V := w8) [cv - W8 1]
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        wp_apply wp_slice_append (V := w8) (t := go.uint8) sl _ _ [cv - W8 1] (DFrac.own 1)
          $$ [Hsl Hcap Hsl2] as %sl' ⟨Hsl, Hcap, -⟩
        · iframe
        wp_for_post
        have hcvz : sint.Z (W64 (uint.Z cv)) = ((c0 + 1 : Nat) : Int) := by
          rw [Hcv]
          simp only [chainLink, uint.Z, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]
          simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
        rw [hcvz]
        simp only [show (0 : Int) ≤ ((c0 + 1 : Nat) : Int) ∧ ((c0 + 1 : Nat) : Int) < 36 by omega,
          _root_.and_self, ↓reduceIte]
        wp_apply crypto.sha1.wp_load_array_elem (t := go.uint8) next_ptr 36 (nexts st k) (c0 + 1)
          (chainLink (lastWith st c0 sN)) (by
            simp only [nexts, List.getElem?_map, List.getElem?_range (show c0 + 1 < 36 by omega)]
            simp only [Option.map_some, Option.some.injEq]
            simp only [show ¬ (c0 + 1 = 0 ∨ k < c0 + 1) by omega, ↓reduceIte]
            simp [hc0s]) $$ [next] as next
        · iframe
        have hcv1 : cv - W8 1 = BitVec.ofNat 8 c0 := by
          rw [Hcv]; simp only [chainLink, W8]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
          omega
        rw [hcv1, show List.map (BitVec.ofNat 8) P ++ [BitVec.ofNat 8 c0] =
          List.map (BitVec.ofNat 8) (P ++ [c0]) by simp]
        iframe
        iexists _, sl', P ++ [c0], c0
        iframe
        ipureintro
        have hc0P : c0 ∉ P := by
          intro h; have := (HQm c0).1 h; omega
        refine ⟨by omega, rfl, List.nodup_append.2 ⟨HQnd, List.nodup_singleton _, ?_⟩, ?_⟩
        · intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb
          intro h; subst h; exact hc0P ha
        · intro c
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro (h | h)
            · have := (HQm c).1 h; omega
            · subst h; omega
          · rintro ⟨h1, h2 | ⟨h2, h3⟩⟩
            · exact Or.inl ((HQm c).2 ⟨h1, Or.inl h2⟩)
            · rcases Nat.lt_or_ge c bnd with h4 | h4
              · rcases Nat.lt_or_ge c0 c with h5 | h5
                · exact absurd h2 (hc0max c h5 h4)
                · exact Or.inr (by omega)
              · exact Or.inl ((HQm c).2 ⟨h1, Or.inr ⟨h2, h4⟩⟩)
      | none =>
        have hnone := lastWith_none hlw
        rw [hlw] at Hcv
        have hz : (cv = W8 0) = True := by rw [Hcv]; simp [chainLink]
        have hft : ((#false : val) = #true) = False :=
          eq_false (fun h => Bool.false_ne_true (go.intoVal_inj h))
        simp only [hz, _root_.decide_true, Bool.not_true, hft, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        wp_for_post
        iframe
        iexists sv - W64 1, sl, P
        iframe
        ipureintro
        have hsv1 : sint.Z (sv - W64 1) = sint.Z sv - 1 := by word
        refine ⟨by omega, by omega, HQnd, fun c => ?_⟩
        rw [HQm c, show (sint.Z (sv - W64 1)).toNat = sN - 1 by omega]
        constructor
        · rintro ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rcases Nat.lt_or_ge sN (st c) with h3 | h3
          · exact Or.inl h3
          · refine Or.inr ⟨by omega, ?_⟩
            by_contra h4
            exact hnone c (by omega) (by omega)
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      have hP0 : ∀ c, c ∈ P ↔ c < k ∧ 0 < st c := by
        intro c; rw [HPm c, show (sint.Z sv).toNat = 0 by
          rw [show sint.Z (W64 0) = 0 from rfl] at hs; omega]
      set Fn : Nat → Nat := fun c => (F.getD c 0).toNat with hFn
      set Tn : Nat → Nat := fun c => (T.getD c 0).toNat with hTn
      set stepf : Nat → Nat → List UInt8 → List UInt8 :=
        fun c j v => BtcLean.Shrincs.hashF pkSeed (adr c j) v with hstepf
      have hstep16 : ∀ c j v, (stepf c j v).length = 16 := by
        intro c j v; simp [hstepf]
      set pre : List w8 := ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) with hpre
      set Ab : List w8 := ofU8 (BtcLean.Shrincs.Address.pack layer idx ty w1 0 0) with hAb
      set ll : Loc := t.[hasher, go!"lanes"] with hll
      icases hasher_lanes_acc K KS t v $$ Hhv with ⟨Hll, Hback⟩
      wp_apply wpSetPrefix K ll v.lanes' adrs Ab da (by simp [hAb, ofU8,
        BtcLean.Shrincs.Address.pack_length]) $$ [Hll Ha] as ⟨Hll, Ha⟩
      · iframe
      generalize hvt : v.lanes'.tail' = vt
      generalize hvo : v.lanes'.out' = vo
      cases vt with | mk tl0 => ?_
      cases vo with | mk ol0 => ?_
      icases lanes_acc K ll _ $$ Hll with ⟨Hh, Htl, Hol, Hlb⟩
      ihave %Ht4 := array_len _ _ _ _ $$ Htl
      ihave %Ho4 := array_len _ _ _ _ $$ Hol
      ihave Hll := Hlb $$ %(array.mk 16 (List.take 16 Ab)) %(array.mk 4 tl0)
        %(array.mk 4 ol0) Hh Htl Hol
      have hx0 : xbytes stepf X Fn Tn k 0 P (fun _ => 0) = X := by
        unfold xbytes
        conv_rhs => rw [← concat_chunks k X hX]
        congr 1
        apply List.map_congr_left
        intro c hc
        have hc := List.mem_range.mp hc
        unfold xcur
        split_ifs with hcond
        · rfl
        · have h1 := (hP0 c)
          have h2 := hFT c hc
          simp only [hst] at h1
          have h3 : Tn c = Fn c := by
            simp only [hTn, hFn]
            by_contra h4
            exact hcond (Or.inl (h1.2 ⟨hc, by omega⟩))
          rw [h3, cval_start]
      rw [show (zero_val (GoArray lane 4)) = array.mk 4 (zero_val (GoArray lane 4)).arr from rfl,
        show (zero_val w64) = W64 ((0 : Nat) : Int) from rfl]
      ihave IF : iprop(∃ (a : Nat) (P : List Nat) (sc ss : Nat → Nat) (sl : GoSlice)
          (rs : List lane) (tl : List (GoArray w8 48)) (ol : List node),
          "active" ∷ active_ptr ↦ W64 (a : Int) ∗ "todo" ∷ todo_ptr ↦ sl ∗
          "Hsl" ∷ sl ↦* P.map (BitVec.ofNat 8) ∗
          "running" ∷ running_ptr ↦ (array.mk 4 rs : GoArray lane 4) ∗
          "Hll" ∷ ll ↦ lanes.mk (array.mk 16 (List.take 16 Ab)) (array.mk 4 tl) (array.mk 4 ol) ∗
          "Hx" ∷ x ↦* ofU8 (xbytes stepf X Fn Tn k a P sc) ∗
          "%Hok" ∷ ⌜SlotsOK k Fn Tn a P sc ss ∧ LanesOK stepf X Fn T a sc ss rs tl ol⌝)
          $$ [active todo Hsl running Hll Hx]
      · iexists 0, P, (fun _ => 0), (fun _ => 0), sl, (zero_val (GoArray lane 4)).arr, tl0, ol0
        rw [hx0]
        iframe
        ipureintro
        refine ⟨⟨by omega, HPnd, fun c hc => ?_, fun p hp => by omega,
          fun p hp => by omega⟩, rfl, by omega, by omega, fun p hp => by omega,
          fun p hp => by omega⟩
        have h1 := (hP0 c).1 hc
        simp only [hst] at h1
        exact ⟨h1.1, by simp only [hTn, hFn]; omega⟩
      wp_for IF
      obtain ⟨Hsk, Hlk⟩ := Hok
      have ha4 := Hsk.le4
      have haz : sint.Z (W64 (a : Int)) = (a : Int) := by
        have : (a : Int) < 2 ^ 63 := by omega
        word
      rw [haz, show sint.Z (W64 4) = 4 from rfl]
      ihave %HslL := ownSlice_len _ _ _ $$ Hsl
      have hslz : sint.Z sl.len = (P.length : Int) := by
        have h1 : (P.map (BitVec.ofNat 8)).length = (sint.Z sl.len).toNat := HslL.1
        have := HslL.2; simp at h1; omega
      have hft : ((#false : val) = #true) = False :=
        eq_false (fun h => Bool.false_ne_true (go.intoVal_inj h))
      iapply wp_wand (Φ := fun v => iprop(⌜v = #(decide ((a : Int) < 4 ∧ P ≠ []))⌝ ∗
          todo_ptr ↦ sl ∗ sl ↦* P.map (BitVec.ofNat 8))) $$ [todo Hsl]
      · by_cases ha : (a : Int) < 4
        · simp only [ha, _root_.decide_true]
          wp_auto
          rw [hslz]
          iframe
          ipureintro
          congr 1
          simp only [true_and, ne_eq, decide_eq_decide, show sint.Z (W64 0) = 0 from rfl]
          simp only [Int.natCast_pos, List.length_pos_iff, ne_eq]
        · simp only [ha, decide_false]
          wp_auto
          iframe
          ipureintro
          simp
      iintro %vc ⟨%hvc, todo, Hsl⟩
      subst hvc
      by_cases hgo : (a : Int) < 4 ∧ P ≠ []
      · obtain ⟨ha, hPne⟩ := hgo
        obtain ⟨c, P', rfl⟩ := List.exists_cons_of_ne_nil hPne
        simp only [ha, hPne, ne_eq, not_false_eq_true, and_self, _root_.decide_true, ↓reduceIte]
        wp_auto
        ihave %HslW := ownSlice_wf _ _ _ $$ Hsl
        have hc0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
          rw [hslz]; simp
        simp only [hc0]
        wp_apply wp_load_slice_index (t := go.uint8) sl (sint.Z (W64 0)) _ (DFrac.own 1)
          (BitVec.ofNat 8 c) hc0.1 $$ [Hsl] as Hsl
        · iframe; ipureintro; rfl
        have hc1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z sl.len ∧
            sint.Z sl.len ≤ sint.Z sl.cap := ⟨by decide, by rw [hslz]; simp, HslW.2⟩
        simp only [hc1, _root_.and_self, ↓reduceIte]
        have e := ownSlice_slice (V := w8) (GF := GF) (W64 1) sl.len sl (DFrac.own 1)
          ((c :: P').map (BitVec.ofNat 8)) ⟨hc1.1, hc1.2.1, le_rfl⟩
        have hsub : subslice (sint.nat (W64 1)) (sint.nat sl.len)
            ((c :: P').map (BitVec.ofNat 8)) = P'.map (BitVec.ofNat 8) := by
          have h1 : sint.nat sl.len = (c :: P').length := by
            change (sint.Z sl.len).toNat = _
            rw [hslz]; simp
          rw [h1, show sint.nat (W64 1) = 1 from rfl]
          simp [subslice]
        rw [hsub] at e
        icases e.1 $$ Hsl with ⟨-, Hsl, -⟩
        wp_auto
        obtain ⟨hck, hcFT⟩ := Hsk.memP c (by simp)
        have hcz : sint.Z (W64 (uint.Z (BitVec.ofNat 8 c : w8))) = (c : Int) := by
          have : uint.Z (BitVec.ofNat 8 c : w8) = (c : Int) := by
            simp only [uint.Z, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
          rw [this]
          simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
        rw [hcz]
        have hcF : 0 ≤ (c : Int) ∧ (c : Int) < sint.Z fr.len := ⟨by omega, by rw [hfl]; omega⟩
        have hcT : 0 ≤ (c : Int) ∧ (c : Int) < sint.Z tos.len := ⟨by omega, by rw [htl]; omega⟩
        simp only [hcF]
        wp_apply wp_load_slice_index (t := go.uint32) fr (c : Int) F df (F[c]'(by omega))
          (by omega) $$ [Hf] as Hf
        · iframe; ipureintro; simp [List.getElem?_eq_getElem (show c < F.length by omega)]
        rw [hcz]
        simp only [hcT]
        wp_apply wp_load_slice_index (t := go.uint32) tos (c : Int) T dt (T[c]'(by omega))
          (by omega) $$ [Ht] as Ht
        · iframe; ipureintro; simp [List.getElem?_eq_getElem (show c < T.length by omega)]
        rw [haz]
        simp only [show (0 : Int) ≤ (a : Int) ∧ (a : Int) < 4 from ⟨by omega, ha⟩]
        wp_apply crypto.sha1.wp_store_array_elem (t := lane.ty) running_ptr 4 rs a
          (by have := Hlk.1; omega) _ $$ [running] as running
        · iframe
        rw [hcz]
        simp only [hcF]
        wp_apply wp_load_slice_index (t := go.uint32) fr (c : Int) F df (F[c]'(by omega))
          (by omega) $$ [Hf] as Hf
        · iframe; ipureintro; simp [List.getElem?_eq_getElem (show c < F.length by omega)]
        have hxl := xbytes_length stepf X Fn Tn k a (c :: P') sc hstep16 hX
        ihave %HxL := ownSlice_len _ _ _ $$ Hx
        ihave %HxW := ownSlice_wf _ _ _ $$ Hx
        have hxz : sint.Z x.len = ((16 * k : Nat) : Int) := by
          have h1 : (ofU8 (xbytes stepf X Fn Tn k a (c :: P') sc)).length =
            (sint.Z x.len).toNat := HxL.1
          simp only [ofU8, List.length_map, hxl] at h1
          have := HxL.2; omega
        have hlo : W64 (uint.Z (BitVec.ofNat 8 c : w8)) * W64 16 = W64 ((16 * c : Nat) : Int) := by
          have : uint.Z (BitVec.ofNat 8 c : w8) = (c : Int) := by
            simp only [uint.Z, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
          rw [this]
          apply BitVec.eq_of_toNat_eq
          simp only [W64, BitVec.toNat_mul, BitVec.toNat_ofInt]
          push_cast
          omega
        have hloz : sint.Z (W64 ((16 * c : Nat) : Int)) = ((16 * c : Nat) : Int) := by
          have : ((16 * c : Nat) : Int) < 2 ^ 63 := by omega
          word
        rw [hlo, hloz]
        simp only [show 0 ≤ ((16 * c : Nat) : Int) ∧ ((16 * c : Nat) : Int) ≤ sint.Z x.len ∧
          sint.Z x.len ≤ sint.Z x.cap from ⟨by omega, by rw [hxz]; omega, HxW.2⟩,
          _root_.and_self, ↓reduceIte]
        have hsl16 : 16 ≤ sint.Z (slice.slice x w8 (W64 ((16 * c : Nat) : Int)) x.len).len := by
          have hsub : sint.Z (x.len - W64 ((16 * c : Nat) : Int)) =
              sint.Z x.len - sint.Z (W64 ((16 * c : Nat) : Int)) := by word
          simp only [slice.slice, hsub, hxz, hloz]
          omega
        wp_apply HP _ hsl16
        rw [hloz]
        have hxc : chunkAt (xbytes stepf X Fn Tn k a (c :: P') sc) c = chunkAt X c := by
          rw [xbytes_chunk stepf X Fn Tn k a (c :: P') sc hstep16 hX c hck,
            xcur_pending _ _ _ _ _ _ _ _ (by simp)]
        have hleft : ((ofU8 (xbytes stepf X Fn Tn k a (c :: P') sc)).drop (16 * c)).take 16 =
            ofU8 (chunkAt X c) := by
          rw [← hxc]; simp only [ofU8, chunkAt, List.map_drop, List.map_take]
        icases slice_chunk_acc x (ofU8 (xbytes stepf X Fn Tn k a (c :: P') sc)) (16 * c)
          (by simp [hxl]; omega) $$ Hx with ⟨Hleft, Hxback⟩
        rw [hleft]
        have hchl : (chunkAt X c).length = 16 := by simp [chunkAt]; omega
        wp_apply wpLanesSetNil K ll (lanes.mk (array.mk 16 (List.take 16 Ab)) (array.mk 4 tl)
          (array.mk 4 ol)) a (by omega) (W16 (uint.Z (BitVec.ofNat 8 c : w8))) F[c]
          _ (chunkAt X c) (DFrac.own 1) hchl $$ [Hll Hleft] as ⟨Hll, Hleft⟩
        · iframe
        ihave Hx := Hxback $$ %_ %(by simp [ofU8, hchl]) Hleft
        rw [← hleft, take_window_drop]
        wp_for_post
        obtain ⟨Hsk', hx'⟩ := Hsk.fill (show a < 4 by omega)
        have hxeq : xbytes stepf X Fn Tn k (a + 1) P' (Function.update sc a c) =
            xbytes stepf X Fn Tn k a (c :: P') sc := by
          unfold xbytes; congr 1; apply List.map_congr_left; intro d _; exact hx' stepf X d
        have hw16 : (W16 (uint.Z (BitVec.ofNat 8 c : w8))).toNat = c := by
          simp only [W16, uint.Z, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
          rw [Nat.mod_eq_of_lt (show c < 2 ^ 8 by omega)]
          omega
        have ha1 : W64 (a : Int) + W64 1 = W64 ((a + 1 : Nat) : Int) := by
          apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
          push_cast; omega
        rw [ha1, hw16]
        iframe
        iexists a + 1, P', Function.update sc a c, Function.update ss a (Fn c),
          slice.slice sl w8 (W64 1) sl.len,
          rs.set a { chain' := BitVec.ofNat 8 c, step' := F[c], stop' := T[c] },
          tl.set a (array.mk 48 (ShrincsLanes.laneTail c (F[c]).toNat (chunkAt X c))), ol
        rw [hxeq]
        iframe
        ipureintro
        obtain ⟨hrl, htl4, hol, hrs, hts⟩ := Hlk
        refine ⟨Hsk', by simp [hrl], by simp [htl4], hol, fun p hp => ?_, fun p hp => ?_⟩
        · by_cases hpa : p = a
          · subst hpa
            rw [List.getElem?_set_self (by omega)]
            simp only [Function.update_self, hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq,
              List.getD_eq_getElem _ _ (show c < F.length by omega),
              List.getD_eq_getElem _ _ (show c < T.length by omega)]
          · rw [List.getElem?_set_ne (Ne.symm hpa), Function.update_of_ne hpa,
              Function.update_of_ne hpa]
            exact hrs p (by omega)
        · by_cases hpa : p = a
          · subst hpa
            rw [List.getElem?_set_self (by omega)]
            simp only [Function.update_self, cval_start]
            simp [hFn, List.getElem?_eq_getElem (show c < F.length by omega)]
          · rw [List.getElem?_set_ne (Ne.symm hpa), Function.update_of_ne hpa,
              Function.update_of_ne hpa]
            exact hts p (by omega)
      · have hfull : a < 4 → P = [] := by
          intro h; by_contra h'; exact hgo ⟨by omega, h'⟩
        simp only [hgo, decide_false, hft, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
        wp_auto
        ihave IO : iprop(∃ (a : Nat) (P : List Nat) (sc ss : Nat → Nat) (sl : GoSlice)
            (rs : List lane) (tl : List (GoArray w8 48)) (ol : List node) (vh : hasher)
            (bs' : List w8),
            "active" ∷ active_ptr ↦ W64 (a : Int) ∗ "todo" ∷ todo_ptr ↦ sl ∗
            "Hsl" ∷ sl ↦* P.map (BitVec.ofNat 8) ∗
            "running" ∷ running_ptr ↦ (array.mk 4 rs : GoArray lane 4) ∗
            "Hll" ∷ ll ↦ lanes.mk (array.mk 16 (List.take 16 Ab)) (array.mk 4 tl) (array.mk 4 ol) ∗
            "Hx" ∷ x ↦* ofU8 (xbytes stepf X Fn Tn k a P sc) ∗
            "Hback" ∷ (∀ lv : lanes, ll ↦ lv -∗ t ↦ { vh with lanes' := lv }) ∗
            "Hdig" ∷ sha256Digest ii bs' ∗
            "%Hok" ∷ ⌜SlotsOK k Fn Tn a P sc ss ∧ LanesOK stepf X Fn T a sc ss rs tl ol ∧
              (a < 4 → P = []) ∧ DigestFields vh ii ∧ marshaled pre vh.midstate'.arr⌝)
            $$ [active todo Hsl running Hll Hx Hback Hdig]
        · iexists a, P, sc, ss, sl, rs, tl, ol, v, bs
          iframe
          ipureintro
          exact ⟨Hsk, Hlk, hfull, Hdf, Hms⟩
        clear Hsk Hlk hfull hgo ha4 haz HslL hslz
        wp_for IO
        obtain ⟨Hsk, Hlk, hfull, Hdf', Hms'⟩ := Hok
        have ha4 := Hsk.le4
        have haz : sint.Z (W64 (a : Int)) = (a : Int) := by
          have : (a : Int) < 2 ^ 63 := by omega
          word
        rw [haz]
        by_cases ha0 : (0 : Int) < a
        · rw [show sint.Z (W64 0) = 0 from rfl]
          simp only [ha0, _root_.decide_true, ↓reduceIte]
          wp_auto
          ihave Ht' := Hback $$ Hll
          wp_apply wpCompress K KS H.generic marshaled H.unmarshal H.append t
            ({ vh with lanes' := (lanes.mk (array.mk 16 (List.take 16 Ab)) (array.mk 4 tl)
              (array.mk 4 ol)) } : hasher) ii bs' pre a Hdf' Hms'
              (by simp [hpre, ofU8, Hpk, BtcLean.Shrincs.zeros,
              BtcLean.Shrincs.replicate]) ha4 $$ [Ht' Hdig] as ⟨⟨%bf, %stv, Ht'⟩, ⟨%bs'', Hdig⟩⟩
          · iframe
          icases hasher_lanes_acc K KS t _ $$ Ht' with ⟨Hll, Hback⟩
          obtain ⟨hco4, hcop⟩ := compressOuts_slots pkSeed Hpk layer idx ty w1 adr hadr X Fn Tn T
            k a P sc ss rs tl ol hk hX Hsk Hlk
          ihave II : iprop(∃ (i a : Nat) (P : List Nat) (sc ss : Nat → Nat) (sl : GoSlice)
              (rs : List lane) (tl : List (GoArray w8 48)) (ol : List node),
              "ri" ∷ i_ptr ↦ W64 (i : Int) ∗
              "active" ∷ active_ptr ↦ W64 (a : Int) ∗ "todo" ∷ todo_ptr ↦ sl ∗
              "Hsl" ∷ sl ↦* P.map (BitVec.ofNat 8) ∗
              "running" ∷ running_ptr ↦ (array.mk 4 rs : GoArray lane 4) ∗
              "Hll" ∷ ll ↦ lanes.mk (array.mk 16 (List.take 16 Ab)) (array.mk 4 tl)
                (array.mk 4 ol) ∗
              "Hx" ∷ x ↦* ofU8 (xbytes stepf X Fn Tn k a P sc) ∗
              "%Hok" ∷ ⌜SlotsOK k Fn Tn a P sc ss ∧ LanesOK stepf X Fn T a sc ss rs tl ol ∧
                (a < 4 → P = []) ∧ i ≤ a ∧ ∀ p, i ≤ p → p < a →
                  ol[p]? = some (array.mk 16 (ofU8 (cval stepf X Fn (sc p) (ss p + 1))))⌝)
              $$ [i active todo Hsl running Hll Hx]
          · iexists 0, a, P, sc, ss, sl, rs, tl,
              compressOuts pre (lanes.mk (array.mk 16 (List.take 16 Ab)) (array.mk 4 tl)
                (array.mk 4 ol)) a
            iframe
            ipureintro
            obtain ⟨hrl, htl, -, hrs, hts⟩ := Hlk
            exact ⟨Hsk, ⟨hrl, htl, hco4, hrs, hts⟩, hfull, by omega, fun p _ hp => hcop p hp⟩
          clear Hsk Hlk hfull hco4 hcop ha0 ha4 haz
          wp_for II
          obtain ⟨Hsk, Hlk, hfull, hia, hol⟩ := Hok
          have ha4 := Hsk.le4
          have haz : sint.Z (W64 (a : Int)) = (a : Int) := by
            have : (a : Int) < 2 ^ 63 := by omega
            word
          have hiz : sint.Z (W64 (i : Int)) = (i : Int) := by
            have : (i : Int) < 2 ^ 63 := by omega
            word
          rw [haz, hiz]
          by_cases hi : i < a
          · simp only [show (i : Int) < a by omega, _root_.decide_true, ↓reduceIte]
            obtain ⟨hrl, htl4, hol4, hrs, hts⟩ := Hlk
            have hri := hrs i hi
            wp_auto
            rw [hiz]
            simp only [show (0 : Int) ≤ i ∧ (i : Int) < 4 by omega, _root_.and_self, ↓reduceIte]
            icases array_acc (V := lane) running_ptr (i : Int) _ 4 (array.mk 4 rs) _ (by omega)
              (by simp only [Int.toNat_natCast]; exact hri) $$ running with ⟨Hr, Hrback⟩
            wp_auto
            obtain ⟨hsck, hfs, hstT, hscP⟩ := Hsk.slot i hi
            have hT15 := (hFT (sc i) hsck).2
            have hsucc : uint.Z (BitVec.ofNat 32 (ss i) + W32 1) = ((ss i + 1 : Nat) : Int) := by
              simp only [uint.Z, W32, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
              simp only [hTn] at hstT
              push_cast
              omega
            have hTz : uint.Z (T.getD (sc i) 0) = ((Tn (sc i) : Nat) : Int) := rfl
            rw [hsucc, hTz]
            icases lanes_acc K ll _ $$ Hll with ⟨Hhd, Htl, Hol, Hlb⟩
            ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
            by_cases hadv : ss i + 1 < Tn (sc i)
            · simp only [show ((ss i + 1 : Nat) : Int) < ((Tn (sc i) : Nat) : Int) by omega,
                _root_.decide_true]
              wp_auto
              rw [hiz, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
              have hti := hts i hi
              rw [List.getElem?_eq_getElem (show i < tl.length by omega)] at hti
              icases array_acc (V := GoArray w8 48) (ll.[lanes, go!"tail"]) (i : Int) _ 4
                (array.mk 4 tl) (tl[i]'(by omega)) (by omega)
                (by simp [List.getElem?_eq_getElem (show i < tl.length by omega)])
                $$ Htl with ⟨Te, Tw⟩
              set E := arrayIndexRef (GoArray w8 48) (i : Int) (ll.[lanes, go!"tail"]) with hE
              wp_auto
              wp_method_call
              wp_auto
              set cv := cval stepf X Fn (sc i) (ss i) with hcv
              set cv' := cval stepf X Fn (sc i) (ss i + 1) with hcv'
              have hcvl : cv.length = 16 := cval_length _ _ _ _ _ hstep16 (by omega)
              have hcvl' : cv'.length = 16 := cval_length _ _ _ _ _ hstep16 (by omega)
              have hB0l : (ShrincsLanes.laneTail (sc i) (ss i) cv).length = 48 :=
                ShrincsLanes.laneTail_length _ _ _ hcvl
              rw [show tl[i] = array.mk ((48 : Nat) : Int) (ShrincsLanes.laneTail (sc i) (ss i) cv)
                from Option.some.inj hti]
              have hw : (BitVec.ofNat 32 (ss i) + W32 1 : w32).toNat = ss i + 1 := by
                simp only [W32, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
                simp only [hTn] at hstT
                omega
              have c2 := wpPutUint32Tail (GF := GF) (zero_val _) E 48 2
                (ShrincsLanes.laneTail (sc i) (ss i) cv) (BitVec.ofNat 32 (ss i) + W32 1) hB0l
                (by omega) (by norm_num)
              simp only [Nat.cast_ofNat] at c2
              wp_apply c2 $$ [Te] as Te
              · iexact Te
              rw [hiz, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
              have hoi := hol i (le_refl i) hi
              icases array_acc (V := node) (ll.[lanes, go!"out"]) (i : Int) _ 4
                (array.mk 4 ol) (array.mk 16 (ofU8 cv')) (by omega)
                (by simpa using hoi) $$ Hol with ⟨Oe, Ow⟩
              set EO := arrayIndexRef node (i : Int) (ll.[lanes, go!"out"]) with hEO
              wp_auto
              rw [hiz, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
              wp_auto
              set B1 := List.take 2 (ShrincsLanes.laneTail (sc i) (ss i) cv) ++
                ofU8 (BtcLean.Shrincs.toBytesBE 4 (BitVec.ofNat 32 (ss i) + W32 1).toNat) ++
                List.drop (2 + 4) (ShrincsLanes.laneTail (sc i) (ss i) cv) with hB1
              have hB1l : B1.length = 48 := by
                simp [hB1, hB0l, ofU8, BtcLean.Shrincs.toBytesBE_length]
              have hX16 : (ofU8 cv').length = 16 := by simp [ofU8, hcvl']
              have c3 := wpCopyArrayInto (GF := GF) E 48 6 B1 EO 16 (ofU8 cv') (DFrac.own 1)
                hB1l hX16 (by omega) (by norm_num)
              simp only [Nat.cast_ofNat] at c3
              wp_apply c3 $$ [Te Oe] as %r3 ⟨Te, Oe⟩
              · iframe
              rw [hB1, hw, laneTail_advance _ _ _ _ _ hcvl hcvl']
              wp_for_post
              have hstep : (BitVec.ofNat 32 (ss i) + W32 1 : w32) = BitVec.ofNat 32 (ss i + 1) := by
                apply BitVec.eq_of_toNat_eq; rw [hw]; simp only [BitVec.toNat_ofNat]
                simp only [hTn] at hstT; omega
              rw [hstep] at *
              ihave running := Hrback $$ Hr
              ihave Htl := Tw $$ Te
              ihave Hol := Ow $$ Oe
              ihave Hll := Hlb $$ Hhd Htl Hol
              have hi1 : W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) := by
                apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
                push_cast; omega
              rw [hi1]
              simp only [Int.toNat_natCast]
              iframe
              iexists i + 1, a, P, sc, Function.update ss i (ss i + 1), sl,
                rs.set i (lane.mk (BitVec.ofNat 8 (sc i)) (BitVec.ofNat 32 (ss i + 1))
                  (T.getD (sc i) 0)),
                tl.set i (array.mk 48 (ShrincsLanes.laneTail (sc i) (ss i + 1) cv')),
                ol.set i (array.mk 16 (ofU8 cv'))
              iframe
              ipureintro
              refine ⟨Hsk.advance hi hadv, ⟨by simp [hrl], by simp [htl4], by simp [hol4],
                fun p hp => ?_, fun p hp => ?_⟩, hfull, by omega, fun p hp1 hp2 => ?_⟩
              · by_cases hpi : p = i
                · subst hpi; simp [List.getElem?_set_self (show p < rs.length by omega)]
                · rw [List.getElem?_set_ne (Ne.symm hpi), Function.update_of_ne hpi]
                  exact hrs p hp
              · by_cases hpi : p = i
                · subst hpi; simp [List.getElem?_set_self (show p < tl.length by omega), hcv']
                · rw [List.getElem?_set_ne (Ne.symm hpi), Function.update_of_ne hpi]
                  exact hts p hp
              · rw [List.getElem?_set_ne (by omega), Function.update_of_ne (by omega)]
                exact hol p (by omega) hp2
            · have hfin : ss i + 1 = Tn (sc i) := by omega
              simp only [show ¬ (((ss i + 1 : Nat) : Int) < ((Tn (sc i) : Nat) : Int)) by omega,
                _root_.decide_false]
              wp_auto
              have hxl := xbytes_length stepf X Fn Tn k a P sc hstep16 hX
              ihave %HxL := ownSlice_len _ _ _ $$ Hx
              ihave %HxW := ownSlice_wf _ _ _ $$ Hx
              have hxz : sint.Z x.len = ((16 * k : Nat) : Int) := by
                have h1 : (ofU8 (xbytes stepf X Fn Tn k a P sc)).length =
                  (sint.Z x.len).toNat := HxL.1
                simp only [ofU8, List.length_map, hxl] at h1
                have := HxL.2; omega
              rw [chunkOffset _ (by omega), chunkOffset_sint _ (by omega)]
              simp only [show 0 ≤ ((16 * sc i : Nat) : Int) ∧
                ((16 * sc i : Nat) : Int) ≤ sint.Z x.len ∧
                sint.Z x.len ≤ sint.Z x.cap from ⟨by omega, by rw [hxz]; omega, HxW.2⟩,
                _root_.and_self, ↓reduceIte]
              wp_auto
              rw [hiz, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
              have hoi := hol i (le_refl i) hi
              set cv' := cval stepf X Fn (sc i) (ss i + 1) with hcv'
              have hcvl' : cv'.length = 16 := cval_length _ _ _ _ _ hstep16 (by omega)
              icases array_acc (V := node) (ll.[lanes, go!"out"]) (i : Int) _ 4
                (array.mk 4 ol) (array.mk 16 (ofU8 cv')) (by omega)
                (by simpa using hoi) $$ Hol with ⟨Oe, Ow⟩
              set EO := arrayIndexRef node (i : Int) (ll.[lanes, go!"out"]) with hEO
              wp_auto
              have hX16 : (ofU8 cv').length = 16 := by simp [ofU8, hcvl']
              wp_apply wpCopyChunkInto x (ofU8 (xbytes stepf X Fn Tn k a P sc)) (16 * sc i)
                (by simp [ofU8, hxl]; omega) EO (ofU8 cv') (DFrac.own 1) hX16 $$ [Hx Oe]
                as %r4 ⟨Hx, Oe⟩
              · iframe
              ihave Hol := Ow $$ Oe
              ihave Hll := Hlb $$ Hhd Htl Hol
              ihave running := Hrback $$ Hr
              rw [show (array.mk 4 ol : GoArray node 4).arr = ol from rfl]
              set ol1 := ol.set (i : Int).toNat (array.mk 16 (ofU8 cv')) with hol1
              have hol1l : ol1.length = 4 := by simp [hol1, hol4]
              set rs1 := rs.set (i : Int).toNat
                (lane.mk (BitVec.ofNat 8 (sc i)) (BitVec.ofNat 32 (ss i) + W32 1)
                (T.getD (sc i) 0)) with hrs1
              have hrs1l : rs1.length = 4 := by simp [hrs1, hrl]
              rw [← ofU8_window]
              ihave %HslL := ownSlice_len _ _ _ $$ Hsl
              have hslz : sint.Z sl.len = (P.length : Int) := by
                have h1 : (P.map (BitVec.ofNat 8)).length = (sint.Z sl.len).toNat := HslL.1
                have := HslL.2; simp at h1; omega
              rw [hslz]
              rcases P with _ | ⟨c, P'⟩
              · simp only [List.length_nil, Nat.cast_zero, show sint.Z (W64 0) = 0 from rfl,
                  lt_self_iff_false, _root_.decide_false]
                wp_auto
                have ha1 : W64 (a : Int) - W64 1 = W64 ((a - 1 : Nat) : Int) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [W64, BitVec.toNat_sub, BitVec.toNat_ofInt]
                  push_cast [show 1 ≤ a by omega]; omega
                have ha1z : sint.Z (W64 ((a - 1 : Nat) : Int)) = ((a - 1 : Nat) : Int) := by
                  have : ((a - 1 : Nat) : Int) < 2 ^ 63 := by omega
                  word
                rw [ha1, ha1z]
                simp only [show (0 : Int) ≤ ((a - 1 : Nat) : Int) ∧ ((a - 1 : Nat) : Int) < 4 from
                  ⟨by omega, by omega⟩, _root_.and_self, ↓reduceIte]
                wp_apply crypto.sha1.wp_load_array_elem (t := lane.ty) running_ptr 4 rs1 (a - 1)
                  (rs1[a - 1]'(by omega)) (List.getElem?_eq_getElem (by omega)) $$ [running]
                  as running
                · iframe
                rw [hiz]
                simp only [show (0 : Int) ≤ i ∧ (i : Int) < 4 from ⟨by omega, by omega⟩,
                  _root_.and_self, ↓reduceIte]
                wp_apply crypto.sha1.wp_store_array_elem (t := lane.ty) running_ptr 4 rs1 i
                  (by omega) _ $$ [running] as running
                · iframe
                icases lanes_acc K ll _ $$ Hll with ⟨Hhd, Htl, Hol, Hlb⟩
                rw [ha1z]
                simp only [show (0 : Int) ≤ ((a - 1 : Nat) : Int) ∧ ((a - 1 : Nat) : Int) < 4 from
                  ⟨by omega, by omega⟩, _root_.and_self, ↓reduceIte]
                wp_apply crypto.sha1.wp_load_array_elem (t := go.ArrayType 48 go.byte)
                  (ll.[lanes, go!"tail"]) 4 tl (a - 1) (tl[a - 1]'(by omega))
                  (List.getElem?_eq_getElem (by omega)) $$ [Htl] as Htl
                · iframe
                rw [hiz]
                simp only [show (0 : Int) ≤ i ∧ (i : Int) < 4 from ⟨by omega, by omega⟩,
                  _root_.and_self, ↓reduceIte]
                wp_apply crypto.sha1.wp_store_array_elem (t := go.ArrayType 48 go.byte)
                  (ll.[lanes, go!"tail"]) 4 tl i (by omega) _ $$ [Htl] as Htl
                · iframe
                rw [ha1z]
                simp only [show (0 : Int) ≤ ((a - 1 : Nat) : Int) ∧ ((a - 1 : Nat) : Int) < 4 from
                  ⟨by omega, by omega⟩, _root_.and_self, ↓reduceIte]
                wp_apply crypto.sha1.wp_load_array_elem (t := node.ty)
                  (ll.[lanes, go!"out"]) 4 ol1 (a - 1) (ol1[a - 1]'(by omega))
                  (List.getElem?_eq_getElem (by omega)) $$ [Hol] as Hol
                · iframe
                rw [hiz]
                simp only [show (0 : Int) ≤ i ∧ (i : Int) < 4 from ⟨by omega, by omega⟩,
                  _root_.and_self, ↓reduceIte]
                wp_apply crypto.sha1.wp_store_array_elem (t := node.ty)
                  (ll.[lanes, go!"out"]) 4 ol1 i (by omega) _ $$ [Hol] as Hol
                · iframe
                wp_for_post
                ihave Hll := Hlb $$ Hhd Htl Hol
                obtain ⟨Hsk', hxi, hxo⟩ := Hsk.swap hi
                have hcvx : cv' = xcur stepf X Fn Tn (a - 1) [] (Function.update sc i (sc (a - 1)))
                    (sc i) := by
                  rw [hxi stepf X, hcv', hfin]
                rw [hcvx, xbytes_update stepf X Fn Tn k a (a - 1) [] [] sc
                  (Function.update sc i (sc (a - 1))) hstep16 hX (sc i) hsck
                  (fun d _ hd => hxo stepf X d hd)]
                iframe
                iexists i, a - 1, [], Function.update sc i (sc (a - 1)),
                  Function.update ss i (ss (a - 1)), sl, rs1.set i (rs1[a - 1]'(by omega)),
                  tl.set i (tl[a - 1]'(by omega)), ol1.set i (ol1[a - 1]'(by omega))
                iframe
                ipureintro
                have hr1 : ∀ p, p ≠ i → rs1[p]? = rs[p]? := fun p hp => by
                  rw [hrs1, Int.toNat_natCast, List.getElem?_set_ne (Ne.symm hp)]
                have ho1 : ∀ p, p ≠ i → ol1[p]? = ol[p]? := fun p hp => by
                  rw [hol1, Int.toNat_natCast, List.getElem?_set_ne (Ne.symm hp)]
                refine ⟨Hsk', ⟨by simp [hrs1l], by simp [htl4], by simp [hol1l],
                  fun p hp => ?_, fun p hp => ?_⟩, fun _ => rfl, by omega, fun p hp1 hp2 => ?_⟩
                · by_cases hpi : p = i
                  · subst hpi
                    rw [List.getElem?_set_self (by omega)]
                    simp only [Function.update_self]
                    rw [← hrs (a - 1) (by omega), ← hr1 (a - 1) (by omega)]
                    exact (List.getElem?_eq_getElem _).symm
                  · rw [List.getElem?_set_ne (Ne.symm hpi), Function.update_of_ne hpi,
                      Function.update_of_ne hpi, hr1 p hpi]
                    exact hrs p (by omega)
                · by_cases hpi : p = i
                  · subst hpi
                    rw [List.getElem?_set_self (by omega)]
                    simp only [Function.update_self]
                    rw [← hts (a - 1) (by omega)]
                    exact (List.getElem?_eq_getElem _).symm
                  · rw [List.getElem?_set_ne (Ne.symm hpi), Function.update_of_ne hpi,
                      Function.update_of_ne hpi]
                    exact hts p (by omega)
                · by_cases hpi : p = i
                  · subst hpi
                    rw [List.getElem?_set_self (by omega)]
                    simp only [Function.update_self]
                    rw [← hol (a - 1) (by omega) (by omega), ← ho1 (a - 1) (by omega)]
                    exact (List.getElem?_eq_getElem _).symm
                  · rw [List.getElem?_set_ne (Ne.symm hpi), Function.update_of_ne hpi,
                      Function.update_of_ne hpi, ho1 p hpi]
                    exact hol p (by omega) (by omega)
              · simp only [List.length_cons, show sint.Z (W64 0) = 0 from rfl,
                  show (0 : Int) < ((P'.length + 1 : Nat) : Int) by omega, _root_.decide_true]
                wp_auto
                obtain ⟨hck, hcFT⟩ := Hsk.memP c (by simp)
                obtain ⟨Hsk', hxi, hxo⟩ := Hsk.restart hi
                set sc' := Function.update sc i c with hsc'
                have hcvx : cv' = xcur stepf X Fn Tn a P' sc' (sc i) := by
                  rw [hxi stepf X, hcv', hfin]
                rw [hcvx, xbytes_update stepf X Fn Tn k a a (c :: P') P' sc sc' hstep16 hX (sc i)
                  hsck (fun d _ hd => hxo stepf X d hd)]
                ihave %HslW := ownSlice_wf _ _ _ $$ Hsl
                have hc0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
                  rw [hslz]; simp
                simp only [hc0]
                wp_apply wp_load_slice_index (t := go.uint8) sl (sint.Z (W64 0)) _ (DFrac.own 1)
                  (BitVec.ofNat 8 c) hc0.1 $$ [Hsl] as Hsl
                · iframe; ipureintro; rfl
                have hc1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z sl.len ∧
                    sint.Z sl.len ≤ sint.Z sl.cap := ⟨by decide, by rw [hslz]; simp, HslW.2⟩
                simp only [hc1, _root_.and_self, ↓reduceIte]
                have e := ownSlice_slice (V := w8) (GF := GF) (W64 1) sl.len sl (DFrac.own 1)
                  ((c :: P').map (BitVec.ofNat 8)) ⟨hc1.1, hc1.2.1, le_rfl⟩
                have hsub : subslice (sint.nat (W64 1)) (sint.nat sl.len)
                    ((c :: P').map (BitVec.ofNat 8)) = P'.map (BitVec.ofNat 8) := by
                  have h1 : sint.nat sl.len = (c :: P').length := by
                    change (sint.Z sl.len).toNat = _
                    rw [hslz]; simp
                  rw [h1, show sint.nat (W64 1) = 1 from rfl]
                  simp [subslice]
                rw [hsub] at e
                icases e.1 $$ Hsl with ⟨-, Hsl, -⟩
                wp_auto
                have hcz : sint.Z (W64 (uint.Z (BitVec.ofNat 8 c : w8))) = (c : Int) := by
                  have : uint.Z (BitVec.ofNat 8 c : w8) = (c : Int) := by
                    simp only [uint.Z, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
                  rw [this]
                  simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
                rw [hcz]
                have hcF : 0 ≤ (c : Int) ∧ (c : Int) < sint.Z fr.len :=
                  ⟨by omega, by rw [hfl]; omega⟩
                have hcT : 0 ≤ (c : Int) ∧ (c : Int) < sint.Z tos.len :=
                  ⟨by omega, by rw [htl]; omega⟩
                simp only [hcF]
                wp_apply wp_load_slice_index (t := go.uint32) fr (c : Int) F df (F[c]'(by omega))
                  (by omega) $$ [Hf] as Hf
                · iframe; ipureintro; simp [List.getElem?_eq_getElem (show c < F.length by omega)]
                rw [hcz]
                simp only [hcT]
                wp_apply wp_load_slice_index (t := go.uint32) tos (c : Int) T dt (T[c]'(by omega))
                  (by omega) $$ [Ht] as Ht
                · iframe; ipureintro; simp [List.getElem?_eq_getElem (show c < T.length by omega)]
                rw [hiz]
                simp only [show (0 : Int) ≤ (i : Int) ∧ (i : Int) < 4 from ⟨by omega, by omega⟩]
                wp_apply crypto.sha1.wp_store_array_elem (t := lane.ty) running_ptr 4 rs1 i
                  (by omega) _ $$ [running] as running
                · iframe
                rw [hcz]
                simp only [hcF]
                wp_apply wp_load_slice_index (t := go.uint32) fr (c : Int) F df (F[c]'(by omega))
                  (by omega) $$ [Hf] as Hf
                · iframe; ipureintro; simp [List.getElem?_eq_getElem (show c < F.length by omega)]
                have hxl' := xbytes_length stepf X Fn Tn k a P' sc' hstep16 hX
                rw [chunkOffset _ (by omega), chunkOffset_sint _ (by omega)]
                simp only [show 0 ≤ ((16 * c : Nat) : Int) ∧ ((16 * c : Nat) : Int) ≤ sint.Z x.len ∧
                  sint.Z x.len ≤ sint.Z x.cap from ⟨by omega, by rw [hxz]; omega, HxW.2⟩,
                  _root_.and_self, ↓reduceIte]
                have hsl16 :
                    16 ≤ sint.Z (slice.slice x w8 (W64 ((16 * c : Nat) : Int)) x.len).len := by
                  have hsub : sint.Z (x.len - W64 ((16 * c : Nat) : Int)) =
                      sint.Z x.len - sint.Z (W64 ((16 * c : Nat) : Int)) := by word
                  simp only [slice.slice, hsub, hxz, chunkOffset_sint _ (show c < 256 by omega)]
                  omega
                wp_apply HP _ hsl16
                rw [chunkOffset_sint _ (by omega)]
                have hxc : chunkAt (xbytes stepf X Fn Tn k a P' sc') c = chunkAt X c := by
                  rw [xbytes_chunk stepf X Fn Tn k a P' sc' hstep16 hX c hck]
                  have := xcur_slot stepf X Fn Tn a P' sc' i hi
                  simp only [hsc', Function.update_self] at this
                  exact this
                have hleft : ((ofU8 (xbytes stepf X Fn Tn k a P' sc')).drop (16 * c)).take 16 =
                    ofU8 (chunkAt X c) := by
                  rw [← hxc]; simp only [ofU8, chunkAt, List.map_drop, List.map_take]
                icases slice_chunk_acc x (ofU8 (xbytes stepf X Fn Tn k a P' sc')) (16 * c)
                  (by simp [hxl']; omega) $$ Hx with ⟨Hleft, Hxback⟩
                rw [hleft]
                have hchl : (chunkAt X c).length = 16 := by simp [chunkAt]; omega
                wp_apply wpLanesSetNil K ll
                  (lanes.mk (array.mk 16 (List.take 16 Ab)) (array.mk 4 tl)
                  (array.mk 4 ol1)) i (by omega) (W16 (uint.Z (BitVec.ofNat 8 c : w8))) F[c]
                  _ (chunkAt X c) (DFrac.own 1) hchl $$ [Hll Hleft] as ⟨Hll, Hleft⟩
                · iframe
                ihave Hx := Hxback $$ %_ %(by simp [ofU8, hchl]) Hleft
                rw [← hleft, take_window_drop]
                have hw16 : (W16 (uint.Z (BitVec.ofNat 8 c : w8))).toNat = c := by
                  simp only [W16, uint.Z, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
                  rw [Nat.mod_eq_of_lt (show c < 2 ^ 8 by omega)]
                  omega
                have hi1 : W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) := by
                  apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
                  push_cast; omega
                wp_for_post
                rw [hi1, hw16]
                iframe
                iexists i + 1, a, P', sc', Function.update ss i (Fn c),
                  slice.slice sl w8 (W64 1) sl.len,
                  rs1.set i (lane.mk (BitVec.ofNat 8 c) F[c] T[c]),
                  tl.set i (array.mk 48 (ShrincsLanes.laneTail c (F[c]).toNat (chunkAt X c))), ol1
                iframe
                ipureintro
                have hr1 : ∀ p, p ≠ i → rs1[p]? = rs[p]? := fun p hp => by
                  rw [hrs1, Int.toNat_natCast, List.getElem?_set_ne (Ne.symm hp)]
                have ho1 : ∀ p, p ≠ i → ol1[p]? = ol[p]? := fun p hp => by
                  rw [hol1, Int.toNat_natCast, List.getElem?_set_ne (Ne.symm hp)]
                refine ⟨Hsk', ⟨by simp [hrs1l], by simp [htl4], hol1l,
                  fun p hp => ?_, fun p hp => ?_⟩,
                  fun h => absurd (hfull h) (List.cons_ne_nil _ _), by omega,
                  fun p hp1 hp2 => ?_⟩
                · by_cases hpi : p = i
                  · subst hpi
                    rw [List.getElem?_set_self (by omega)]
                    simp [hsc', hFn, List.getElem?_eq_getElem (show c < F.length by omega),
                      List.getElem?_eq_getElem (show c < T.length by omega)]
                  · rw [List.getElem?_set_ne (Ne.symm hpi), hsc', Function.update_of_ne hpi,
                      Function.update_of_ne hpi, hr1 p hpi]
                    exact hrs p hp
                · by_cases hpi : p = i
                  · subst hpi
                    rw [List.getElem?_set_self (by omega)]
                    simp only [hsc', Function.update_self, cval_start]
                    simp [hFn, List.getElem?_eq_getElem (show c < F.length by omega)]
                  · rw [List.getElem?_set_ne (Ne.symm hpi), hsc', Function.update_of_ne hpi,
                      Function.update_of_ne hpi]
                    exact hts p hp
                · rw [ho1 p (by omega), hsc', Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega)]
                  exact hol p (by omega) hp2
          · have hia' : i = a := by omega
            subst hia'
            simp only [lt_self_iff_false, _root_.decide_false, ↓reduceIte,
              Bool.false_eq_true]
            wp_for_post
            iframe
            iexists i, P, sc, ss, sl, rs, tl, ol, { vh with buf' := bf, state' := stv }, bs''
            iframe
            ipureintro
            exact ⟨Hsk, Hlk, hfull, Hdf', Hms'⟩
        · have ha00 : a = 0 := by omega
          subst ha00
          have hP0 := hfull (by omega)
          subst hP0
          rw [show sint.Z (W64 0) = 0 from rfl]
          simp only [lt_self_iff_false, Nat.cast_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
          wp_auto
          have hfin : xbytes stepf X Fn Tn k 0 [] sc =
              BtcLean.Shrincs.concat ((List.range k).map fun c =>
                BtcLean.Shrincs.chainSteps (fun j v => BtcLean.Shrincs.hashF pkSeed (adr c j) v)
                  (BtcLean.Shrincs.slice X (16 * c) (16 * c + 16)) (F.getD c 0).toNat
                  ((T.getD c 0).toNat - (F.getD c 0).toNat)) := by
            unfold xbytes
            congr 1
            apply List.map_congr_left
            intro c _
            unfold xcur
            have hno : ¬ (c ∈ ([] : List Nat) ∨ ∃ p < 0, sc p = c) := by simp
            simp only [hno, ↓reduceIte]
            simp only [cval, chunkAt, BtcLean.Shrincs.slice, hFn, hTn, hstepf,
              show 16 * c + 16 - 16 * c = 16 by omega]
          ihave Ht' := Hback $$ Hll
          iapply HΦ
          rw [← hfin]
          iframe
          iexists _, ii, bs'
          iframe
          ipureintro
          exact ⟨Hdf', Hms', Hpk⟩

end
end ShrincsGo
end Perennial
