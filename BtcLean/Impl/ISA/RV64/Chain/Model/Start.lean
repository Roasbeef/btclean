import BtcLean.Impl.ISA.PinnedMemory
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Model.Arena
import BtcLean.Impl.ISA.RV64.WideLoaded

/-!
  # The first memory of the simple program

  A run starts with the code, the constants and the inputs in memory. The
  heap is empty.

  Checked claims:
  * `start_world`: the runtime can serve calls from this memory.
  * `start_loaded` and `start_constant`: the code and the constants are loaded.
  * `start_ready` and `start_ready_of`: a function can start in this memory if
    its ranges lie in the frame of its caller or in the lower memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The memory with the given ranges. All other bytes are zero. -/
def first (parts : List (Word × Array (BitVec 8))) : Memory := Pinned.lookup parts fun _ => 0

/-- No function changes the given ranges. -/
def given (parts : List (Word × Array (BitVec 8))) : Given where
  I x := parts.any (Pinned.within x) = true
  start := first parts

/-- The word of the goroutine with the bound of the stack. -/
def guard : Word × Array (BitVec 8) := (0x0f000010, Pinned.words [0])

/-- The ranges do not meet, and they lie below the heap. -/
def Fit (l : List (Nat × Nat)) : Prop :=
  Pinned.Separate l ∧ ∀ a ∈ l, a.1 + a.2 ≤ 0x10000000

/-- One can compute whether ranges fit. -/
instance (l : List (Nat × Nat)) : Decidable (Fit l) := inferInstanceAs (Decidable (_ ∧ _))

variable {serve : Word → State → State} {parts : List (Word × Array (BitVec 8))}
  {t : Word × Array (BitVec 8)} {i : CodeImage} {x sp : Word} {r : Nat → Word}
  {rs l : List (Word × Nat)} {depth cost : Nat}

private theorem below (fit : Fit (Pinned.sizes parts)) (own : (given parts).I x) :
    x.toNat < 0x10000000 := by
  obtain ⟨t, mem, at_⟩ := List.any_eq_true.mp own
  have at_ := of_decide_eq_true at_
  have := fit.2 _ (List.mem_map_of_mem mem)
  dsimp only at this
  omega

private theorem size_le (fit : Fit (Pinned.sizes parts)) (mem : t ∈ parts) :
    t.1.toNat + t.2.size ≤ 0x10000000 := fit.2 _ (List.mem_map_of_mem mem)

private theorem live_below (m : Memory) (h : x.toNat < 0x10000000) : heap.live m x := by
  refine ⟨.inl (by omega), fun other => ?_⟩
  have other : (x - buffer).toNat < 64 := other
  bv_omega

private theorem live_above (m : Memory) (h : 0x18000100 ≤ x.toNat) : heap.live m x := by
  refine ⟨.inr h, fun other => ?_⟩
  have other : (x - buffer).toNat < 64 := other
  bv_omega

private theorem not_record (h : x.toNat < 0x10000000 ∨ 0x18000100 ≤ x.toNat) :
    ¬heap.records x := fun mine => by
  have mine : (x - counter).toNat < 8 := mine
  bv_omega

private theorem within_part (fit : Fit (Pinned.sizes parts)) (mem : t ∈ parts) :
    Within (given parts).I (t.1, t.2.size) := fun x hit => by
  have hit : (x - t.1).toNat < t.2.size := hit
  have := size_le fit mem
  refine List.any_eq_true.mpr ⟨t, mem, decide_eq_true ?_⟩
  bv_omega

/-- The runtime can serve calls. -/
theorem start_world (fit : Fit (Pinned.sizes parts)) (mem : guard ∈ parts) :
    World (program serve) (given parts) (first parts) where
  still _ _ := rfl
  live _ own := live_below _ (below fit own)
  plain _ own := not_record (.inl (below fit own))
  off x own := by
    have := below fit own
    change x.toNat < 0x20000000 ∨ _
    omega
  stack x floor _ := by
    change 0x20000000 ≤ x.toNat at floor
    exact live_above _ (by omega)
  guard := ⟨show (0x0f000010 : Word).toNat % 8 = 0 by decide,
    show (0x0f000010 : Word).toNat + 8 ≤ 2 ^ 64 by decide, fun _ _ => trivial⟩
  guard_in := by
    have own := within_part fit mem
    rw [guard, Pinned.words_size] at own
    exact own
  tidy := trivial

/-- A constant is loaded. -/
theorem start_constant (fit : Fit (Pinned.sizes parts)) (mem : t ∈ parts) :
    Constant (given parts) t.1 t.2 :=
  ⟨within_part fit mem, Pinned.mapped fit.1 mem (by have := size_le fit mem; omega)⟩

/-- A function is loaded. -/
theorem start_loaded (fit : Fit (Pinned.sizes parts)) (mem : (i.base, i.bytes) ∈ parts)
    (text : i.base.toNat % 2 = 0 ∧ i.base.toNat + i.bytes.size ≤ 0xa00000) :
    Loaded access i (first parts) := by
  refine ⟨(start_constant fit mem).mapped, text.1, by omega, fun j lt => ?_⟩
  change (i.base + BitVec.ofNat 64 j).toNat < 0xa00000
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A function can start. The ranges that it writes lie in the frame of its
caller, or in writable lower memory outside the constants and the inputs. The
ranges that it only reads lie in the lower memory. -/
theorem start_ready_of (fit : Fit (Pinned.sizes parts)) (mem : guard ∈ parts)
    (link : (r 1).toNat % 2 = 0) (thread : r 27 = 0x0f000000#64)
    (stack : 0x20000000 + depth ≤ (r 2).toNat ∧ (r 2).toNat ≤ 0x30000000 ∧ (r 2).toNat % 8 = 0)
    (writes : ∀ s ∈ rs, ∀ x, Hits s x → (r 2).toNat ≤ x.toNat ∧ x.toNat < 0x30000000 ∨
      0x0f001000 ≤ x.toNat ∧ x.toNat < 0x10000000 ∧ ¬(given parts).I x)
    (reads : ∀ s ∈ l, s.1.toNat + s.2 ≤ 0x10000000) (apart : Separate rs l)
    (room : cost ≤ 0x8000000) :
    Ready (program serve) (given parts) r (first parts) rs l depth cost := by
  have low {s : Word × Nat} {x : Word} (mem : s ∈ l) (hit : Hits s x) : x.toNat < 0x10000000 := by
    have := reads s mem
    have hit : (x - s.1).toNat < s.2 := hit
    bv_omega
  have zero : readLE (first parts) 0x0f000010#64 8 = 0 :=
    Pinned.read_words (l := [0]) (start_constant fit mem).mapped (i := 0) (by decide)
  have none : used (first parts) = 0 := by
    have clear (x : Word) (hit : Hits (counter, 8) x) : first parts x = 0 := by
      refine Pinned.lookup_other (Bool.eq_false_iff.mpr fun own => ?_)
      have := below fit own
      have hit : (x - counter).toNat < 8 := hit
      bv_omega
    rw [used, read_agree (heap := first parts) (m := fun _ => 0) clear]
    decide
  exact {
    link := link
    thread := thread
    world := start_world fit mem
    stack := by
      refine ⟨stack.1, stack.2.1, stack.2.2, ?_⟩
      change (readLE (first parts) 0x0f000010#64 8).toNat + depth ≤ _
      rw [zero]
      change 0 + depth ≤ _
      omega
    able := fun s mem x hit => by
      rcases writes s mem x hit with high | ⟨low, bound, free⟩
      · refine ⟨show 0x0f001000 ≤ x.toNat by omega, not_record (.inr (by omega)), fun own => ?_⟩
        have := below fit own
        omega
      · exact ⟨low, not_record (.inl bound), free⟩
    separate := apart
    held := fun s mem x hit => by
      rcases writes s mem x hit with high | ⟨low, bound, free⟩
      · exact ⟨live_above _ (by omega), not_record (.inr (by omega)), .inr high.1⟩
      · exact ⟨live_below _ bound, not_record (.inl bound),
          .inl (show x.toNat < 0x20000000 by omega)⟩
    shown := fun s mem x hit => by
      have := low mem hit
      refine ⟨live_below _ this, not_record (.inl this), .inl ?_⟩
      change x.toNat < 0x20000000
      omega
    room := by
      change cost ≤ 8 * (0x1000000 - used (first parts))
      rw [none]
      omega }

/-- A function can start. Its ranges lie in the frame of its caller, or it
only reads them and they lie in the lower memory. -/
theorem start_ready (fit : Fit (Pinned.sizes parts)) (mem : guard ∈ parts)
    (link : (r 1).toNat % 2 = 0) (thread : r 27 = 0x0f000000#64)
    (stack : 0x20000000 + depth ≤ (r 2).toNat ∧ (r 2).toNat ≤ 0x30000000 ∧ (r 2).toNat % 8 = 0)
    (writes : ∀ s ∈ rs, (r 2).toNat ≤ s.1.toNat ∧ s.1.toNat + s.2 ≤ 0x30000000)
    (reads : ∀ s ∈ l, s.1.toNat + s.2 ≤ 0x10000000) (apart : rs.Pairwise Apart)
    (room : cost ≤ 0x8000000) :
    Ready (program serve) (given parts) r (first parts) rs l depth cost := by
  have high (s : Word × Nat) (mem : s ∈ rs) (x : Word) (hit : Hits s x) :
      (r 2).toNat ≤ x.toNat ∧ x.toNat < 0x30000000 := by
    have := writes s mem
    have hit : (x - s.1).toNat < s.2 := hit
    bv_omega
  refine start_ready_of fit mem link thread stack (fun s mem x hit => .inl (high s mem x hit))
    reads (separate_of apart fun s mem t mem' x hit other => ?_) room
  have := high s mem x hit
  have := reads t mem'
  have other : (x - t.1).toNat < t.2 := other
  bv_omega

end BtcLean.Impl.ISA.RV64.Chain.Model
