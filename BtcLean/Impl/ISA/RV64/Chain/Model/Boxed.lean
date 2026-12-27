import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.RV64.Chain.Model.Extend
import BtcLean.Impl.ISA.RV64.Chain.Model.Images

/-!
  # The transactions of a block in the memory of the simple program

  The theorems about blocks assume an array of structures btcutil.Tx, whose
  caches the program may write. This module puts these structures behind the heap.
  All their other fields are inputs.

  Checked claims:
  * `boxed_extend`: the code, the constants and the other inputs stay in memory.
  * `boxed_ready`: a function that writes the caches can start.
  * `boxes_rows`: the structures satisfy `BoxAt`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide
open BtcLean.Serialize (Codec)

/-- An address in one of `n` structures from the address `0x1a000000` on, but not in its
caches. -/
def BoxPart (n : Nat) (x : Word) : Prop :=
  0x1a000000 ≤ x.toNat ∧ x.toNat < 0x1a000000 + 64 * n ∧
    ((x.toNat - 0x1a000000) % 64 < 8 ∨ 32 ≤ (x.toNat - 0x1a000000) % 64)

/-- The inputs with `n` structures btcutil.Tx, which have the bytes `l`. -/
def boxed (parts : List (Word × Array (BitVec 8))) (n : Nat) (l : List (BitVec 8)) : Given where
  I x := (given parts).I x ∨ BoxPart n x
  start x := if 0x1a000000 ≤ x.toNat then l[x.toNat - 0x1a000000]?.getD 0 else first parts x

variable {serve : Word → State → State} {parts : List (Word × Array (BitVec 8))} {n : Nat}
  {l : List (BitVec 8)}

private theorem below {x : Word} (fit : Fit (Pinned.sizes parts)) (own : (given parts).I x) :
    x.toNat < 0x10000000 := by
  obtain ⟨t, mem, at_⟩ := List.any_eq_true.mp own
  have at_ := of_decide_eq_true at_
  have := fit.2 _ (List.mem_map_of_mem mem)
  dsimp only at this
  omega

/-- The code, the constants and the other inputs stay in memory. -/
theorem boxed_extend (fit : Fit (Pinned.sizes parts)) : Extend (given parts) (boxed parts n l) :=
  fun x own => ⟨.inl own, ite_eq_right (by have := below fit own; omega)⟩

/-- The structures do not touch the code. -/
theorem boxed_frozen : Frozen access (first parts) (boxed parts n l).start := fun x fixed => by
  have fixed : ¬0x0f001000 ≤ x.toNat := fixed
  exact ite_eq_right (by omega)

/-- A function that writes the caches and other words outside the inputs can start. -/
theorem boxed_ready {r : Nat → Word} {rs : List (Word × Nat)} {depth cost : Nat}
    (fit : Fit (Pinned.sizes parts)) (mem : guard ∈ parts) (few : n ≤ 0x40000)
    (link : (r 1).toNat % 2 = 0) (thread : r 27 = 0x0f000000#64)
    (stack : 0x20000000 + depth ≤ (r 2).toNat ∧ (r 2).toNat ≤ 0x30000000 ∧ (r 2).toNat % 8 = 0)
    (writes : ∀ s ∈ rs, ∀ x, Hits s x → (r 2).toNat ≤ x.toNat ∧ x.toNat < 0x30000000 ∨
      0x1a000000 ≤ x.toNat ∧ x.toNat < 0x1c000000 ∧ ¬BoxPart n x ∨
      0x0f001000 ≤ x.toNat ∧ x.toNat < 0x10000000 ∧ ¬(given parts).I x)
    (apart : rs.Pairwise Apart) (room : cost ≤ 0x8000000) :
    Ready (program serve) (boxed parts n l) r (boxed parts n l).start rs [] depth cost := by
  have base := start_world (serve := serve) fit mem
  have far {x : Word} (h : 0x18000100 ≤ x.toNat) (m : Memory) : heap.live m x := by
    refine ⟨.inr h, fun other => ?_⟩
    have other : (x - buffer).toNat < 64 := other
    bv_omega
  have plain {x : Word} (h : x.toNat < 0x10000000 ∨ 0x18000100 ≤ x.toNat) :
      ¬heap.records x := fun mine => by
    have mine : (x - counter).toNat < 8 := mine
    bv_omega
  have near {x : Word} (h : x.toNat < 0x10000000) (m : Memory) : heap.live m x := by
    refine ⟨.inl (by omega), fun other => ?_⟩
    have other : (x - buffer).toNat < 64 := other
    bv_omega
  have same : used (boxed parts n l).start = used (first parts) := by
    unfold used
    rw [read_agree (heap := (boxed parts n l).start) (m := first parts) fun x hit =>
      ite_eq_right (by
        have hit : (x - counter).toNat < 8 := hit
        bv_omega)]
  have none : used (first parts) = 0 := by
    have clear (x : Word) (hit : Hits (counter, 8) x) : first parts x = 0 := by
      refine Pinned.lookup_other (Bool.eq_false_iff.mpr fun own => ?_)
      have := below fit own
      have hit : (x - counter).toNat < 8 := hit
      bv_omega
    rw [used, read_agree (heap := first parts) (m := fun _ => 0) clear]
    decide
  have zero : readLE (boxed parts n l).start 0x0f000010#64 8 = 0 :=
    Pinned.read_words (l := [0]) (Constant.extend (start_constant fit mem)
      (boxed_extend fit)).mapped (i := 0) (by decide)
  exact {
    link := link
    thread := thread
    world := {
      still := fun _ _ => rfl
      live := fun x own => by
        rcases own with own | own
        · have := base.live x own
          change (x.toNat < 0x10000100 + 8 * used (boxed parts n l).start ∨ _) ∧ _
          rw [same]
          exact this
        · exact far (by have := own.1; omega) _
      plain := fun x own => own.elim (base.plain x) fun own =>
        plain (.inr (by have := own.1; omega))
      off := fun x own => own.elim (base.off x) fun own => .inl (by
        have := own.2.1
        change x.toNat < 0x20000000
        omega)
      stack := fun x floor _ => far (by change 0x20000000 ≤ x.toNat at floor; omega) _
      guard := base.guard
      guard_in := fun x hit => .inl (base.guard_in x hit)
      tidy := trivial }
    stack := by
      refine ⟨stack.1, stack.2.1, stack.2.2, ?_⟩
      change (readLE (boxed parts n l).start 0x0f000010#64 8).toNat + depth ≤ _
      rw [zero]
      change 0 + depth ≤ _
      omega
    able := fun s mem x hit => by
      have at_ := writes s mem x hit
      refine ⟨?_, plain (by omega), fun own => own.elim (fun own => ?_) fun own => ?_⟩
      · change 0x0f001000 ≤ x.toNat
        omega
      · have := below fit own
        rcases at_ with high | high | ⟨_, _, off⟩
        · omega
        · omega
        · exact off own
      · have := own.2.1
        rcases at_ with high | ⟨_, _, off⟩ | low
        · omega
        · exact off own
        · have := own.1
          omega
    separate := separate_of apart fun _ _ => away_nil
    held := fun s mem x hit => by
      rcases writes s mem x hit with high | ⟨high, low, _⟩ | ⟨_, low, _⟩
      · exact ⟨far (by omega) _, plain (.inr (by omega)), .inr high.1⟩
      · exact ⟨far (by omega) _, plain (.inr (by omega)),
          .inl (show x.toNat < 0x20000000 by omega)⟩
      · exact ⟨near low _, plain (.inl low), .inl (show x.toNat < 0x20000000 by omega)⟩
    shown := fun _ mem => by cases mem
    room := by
      change cost ≤ 8 * (0x1000000 - used (boxed parts n l).start)
      rw [same, none]
      omega }

/-- The structures btcutil.Tx of the transactions `txs`. The structures wire.MsgTx start
at `c` and the stored bytes at `e`. -/
def boxBodies : Nat → Nat → List Tx → List (BitVec 8)
  | _, _, [] => []
  | c, e, tx :: txs => (le 8 c ++ (le 8 0 ++ (le 8 0 ++ (le 8 0 ++ (le 8 0 ++
      sliceBytes e (Codec.encode tx).length))))) ++
    boxBodies (c + (txBytes c tx).length) (e + (padded (Codec.encode tx)).length) txs

/-- Pointers to `n` structures from the structure `i` on. -/
def boxLinks : Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | i, n + 1 => le 8 (0x1a000000 + 64 * i) ++ boxLinks (i + 1) n

/-- The size of the pointers. -/
theorem boxLinks_length (i n : Nat) : (boxLinks i n).length = 8 * n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [boxLinks, List.length_append, le_length, ih]; omega

/-- The stored bytes of the transactions. -/
def raws (e : Nat) (txs : List Tx) : List (BitVec 8) :=
  bodies (fun _ tx => padded (Codec.encode tx)) e txs

/-- An address in a range. -/
theorem hits_nat {b k : Nat} {x : Word} (hit : Hits (BitVec.ofNat 64 b, k) x)
    (small : b + k ≤ 2 ^ 64) : b ≤ x.toNat ∧ x.toNat < b + k := by
  have hit : (x - BitVec.ofNat 64 b).toNat < k := hit
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hit
  omega

/-- One structure satisfies `BoxAt`, and its caches are empty. -/
theorem box_at {S : Given} (part : ∀ x, BoxPart n x → S.I x) (few : n ≤ 0x40000) {tx : Tx}
    {i c e : Nat} (lt : i < n) (hc : c % 8 = 0) (pos : 0 < e) {rest : List (BitVec 8)}
    (box : Holds ⟨fun _ => True, S.start⟩ (0x1a000000 + 64 * i) ((le 8 c ++ (le 8 0 ++ (le 8 0 ++
      (le 8 0 ++ (le 8 0 ++ sliceBytes e (Codec.encode tx).length))))) ++ rest))
    (msg : Holds S c (txBytes c tx)) (raw : Holds S e (padded (Codec.encode tx))) :
    BoxAt (program serve) S (BitVec.ofNat 64 (0x1a000000 + 64 * i)) tx ∧
      ∀ k < 3, readLE S.start (BitVec.ofNat 64 (0x1a000000 + 64 * i) +
        BitVec.ofNat 64 (8 * (k + 1))) 8 = 0#64 := by
  have big := raw.left.1
  have big' := msg.1
  rw [List.length_map] at big
  have h1 := box.left.right
  have h2 := h1.right
  have h3 := h2.right
  have h4 := h3.right.right
  simp only [le_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4
  have ptr : readLE S.start (BitVec.ofNat 64 (0x1a000000 + 64 * i)) 8 = BitVec.ofNat 64 c :=
    box.left.left.number (by decide) (by omega)
  have ptr' : readLE S.start (BitVec.ofNat 64 (0x1a000000 + (64 * i + 40))) 8 =
      BitVec.ofNat 64 e := h4.left.number (by decide) (by omega)
  have len := h4.right.left.number (by decide) (by omega)
  have cap := h4.right.right.number (by decide) (by omega)
  simp only [le_length, Nat.add_assoc, Nat.reduceAdd] at len cap
  have at_ : (BitVec.ofNat 64 (0x1a000000 + 64 * i)).toNat = 0x1a000000 + 64 * i := by
    rw [BitVec.toNat_ofNat]
    omega
  have cells : BitVec.ofNat 64 (0x1a000000 + 64 * i) + 8#64 =
      BitVec.ofNat 64 (0x1a000000 + 64 * i + 8) := (BitVec.ofNat_add ..).symm
  have own' : BitVec.ofNat 64 (0x1a000000 + 64 * i) + 32#64 =
      BitVec.ofNat 64 (0x1a000000 + 64 * i + 32) := (BitVec.ofNat_add ..).symm
  have slice : BitVec.ofNat 64 (0x1a000000 + 64 * i) + 40#64 =
      BitVec.ofNat 64 (0x1a000000 + (64 * i + 40)) := (BitVec.ofNat_add ..).symm
  refine ⟨⟨⟨?_, ?_, fun _ _ => trivial⟩, ⟨⟨?_, ?_, fun _ _ => trivial⟩, ?_, fun j lt => ?_⟩,
    fun x hit => part x ?_, fun x hit => part x ?_, ?_,
    .inr ⟨_, ?_, ?_, ?_, ?_, le_rfl, by omega⟩⟩, ?_⟩
  · dsimp only; rw [at_]; omega
  · dsimp only; rw [at_]; omega
  · dsimp only; rw [cells, BitVec.toNat_ofNat]; omega
  · dsimp only; rw [cells, BitVec.toNat_ofNat]; omega
  · dsimp only; rw [cells, BitVec.toNat_ofNat]; omega
  · change 0x0f001000 ≤ _
    dsimp only at lt ⊢
    rw [cells, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  · have := hits_nat hit (by omega)
    exact ⟨by omega, by omega, by omega⟩
  · rw [own'] at hit
    have := hits_nat hit (by omega)
    exact ⟨by omega, by omega, by omega⟩
  · rw [ptr]
    exact msg.tx tx hc
  · rw [slice, ptr']
    exact raw.left.map
  · rw [slice, ptr']
    intro zero
    have := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rw [slice, ← BitVec.ofNat_add]
    exact len
  · rw [slice, ← BitVec.ofNat_add]
    exact cap
  · intro k lt
    rw [← BitVec.ofNat_add, Nat.add_assoc]
    match k with
    | 0 => exact h1.left.number (by decide) (by decide)
    | 1 => exact h2.left.number (by decide) (by decide)
    | 2 => exact h3.left.number (by decide) (by decide)

/-- The structures satisfy `BoxAt`, and their caches are empty. -/
theorem boxes_rows {S : Given} (part : ∀ x, BoxPart n x → S.I x) (few : n ≤ 0x40000) :
    ∀ (txs : List Tx) (i a c e : Nat), a % 8 = 0 → c % 8 = 0 → 0 < e →
      i + txs.length ≤ n →
      Holds ⟨fun _ => True, S.start⟩ (0x1a000000 + 64 * i) (boxBodies c e txs) →
      Holds S a (boxLinks i txs.length) → Holds S c (bodies txBytes c txs) →
      Holds S e (raws e txs) →
      Pointers (program serve) S (BoxAt (program serve) S) (BitVec.ofNat 64 a) txs ∧
        ∀ j < txs.length, S.data (BitVec.ofNat 64 (a + 8 * j)) =
          BitVec.ofNat 64 (0x1a000000 + 64 * (i + j)) ∧ ∀ k < 3, readLE S.start
            (BitVec.ofNat 64 (0x1a000000 + 64 * (i + j)) + BitVec.ofNat 64 (8 * (k + 1))) 8 = 0#64
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, fun _ lt => nomatch lt⟩
  | tx :: txs, i, a, c, e, ha, hc, pos, fit, box, link, msg, raw => by
    rw [List.length_cons] at fit
    have at_ := box_at (serve := serve) part few (by omega) hc pos box msg.left raw.left
    have ptr : S.data (BitVec.ofNat 64 a) = BitVec.ofNat 64 (0x1a000000 + 64 * i) :=
      link.left.number (by decide) (by omega)
    have next := box.right
    have link' := link.right
    simp only [List.length_append, le_length, sliceBytes_length, Nat.reduceAdd] at next link'
    rw [Nat.add_assoc, ← Nat.mul_succ] at next
    have even := txBytes_even c tx
    obtain ⟨rows, all⟩ := boxes_rows part few txs (i + 1) (a + 8) _ _ (by omega) (by omega)
      (by omega) (by omega) next link' msg.right raw.right
    refine ⟨⟨link.left.shown ha (by simp), link.left.within (by simp), ?_, ?_⟩, fun j lt => ?_⟩
    · change BoxAt _ _ (S.data _) tx
      rw [ptr]
      exact at_.1
    · rwa [BitVec.ofNat_add] at rows
    · match j with
      | 0 => exact ⟨ptr, at_.2⟩
      | j + 1 =>
        have := all j (by rw [List.length_cons] at lt; omega)
        rwa [show a + 8 * (j + 1) = a + 8 + 8 * j by ring, show i + (j + 1) = i + 1 + j by ring]

end BtcLean.Impl.ISA.RV64.Chain.Model
