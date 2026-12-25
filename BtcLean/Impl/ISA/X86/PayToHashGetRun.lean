import BtcLean.Impl.ISA.X86.PayToHashCalls
import BtcLean.Impl.ISA.X86.PayToHashGet
import BtcLean.Impl.ISA.X86.PayToHashImage
import BtcLean.Impl.ISA.X86.PayToHashItem

/-!
  # The whole getStack routine on x86-64

  Checked claim: every run of the routine returns a new array with the
  headers of all items of the stack, in the order of the stack. It writes no
  object that was in use before.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {main stk sp g link dst : Word}
  {depth d fee cost n : Nat} {I : Word → Prop} {start first m : Memory} {s : State}

/-- The header at the first address is a copy of the one at the second. -/
def Copied (m first : Memory) (dst main : Word) (i : Nat) : Prop :=
  SliceAt m (dst + word (24 * i)) (readLE first (main + word (24 * i)) 8)
    (readLE first (main + word (24 * i) + 8) 8) (readLE first (main + word (24 * i) + 16) 8)

/-- Two slots of an array lie apart. -/
theorem slots_apart {i j : Nat} (ne : i ≠ j) (wide : 24 * i + 24 < 2 ^ 63 ∧ 24 * j + 24 < 2 ^ 63) :
    DisjointRead (dst + word (24 * j)) 24 (dst + word (24 * i)) 24 := by
  intro x hx
  rw [show dst + word (24 * i) + BitVec.ofNat 64 x - (dst + word (24 * j)) =
    word (24 * i + x) - word (24 * j) by simp only [word, BitVec.ofNat_add]; bv_omega]
  simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 24 * j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 24 * i + x < 2 ^ 64 by omega)]
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show 2 ^ 64 - 24 * j + (24 * i + x) = 24 * i + x - 24 * j + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A copy survives a change that spares its slot. -/
theorem Copied.spared {i : Nat} {heap : Memory} {rs : List (Word × Nat)}
    (h : Copied m first dst main i) (writes : Changes rs m heap)
    (clear : Clear rs (dst + word (24 * i)) 24) : Copied heap first dst main i := by
  have part (off : Nat) (le : off + 8 ≤ 24) :
      readLE heap (dst + word (24 * i) + BitVec.ofNat 64 off) 8 =
        readLE m (dst + word (24 * i) + BitVec.ofNat 64 off) 8 :=
    writes.read fun r mem => (clear r mem).field off 8 le
  have front := part 0 (by decide)
  rw [show dst + word (24 * i) + BitVec.ofNat 64 0 = dst + word (24 * i) from
    BitVec.add_zero _] at front
  rw [Copied, SliceAt] at h ⊢
  exact ⟨by simpa using front.trans (by simpa using h.1), (part 8 (by decide)).trans h.2.1,
    (part 16 (by decide)).trans h.2.2⟩

/-- A copy survives a change of another slot. -/
theorem Copied.other {i j : Nat} {heap : Memory} (h : Copied m first dst main i)
    (writes : Changes [(dst + word (24 * j), 24)] m heap) (ne : i ≠ j)
    (wide : 24 * i + 24 < 2 ^ 63 ∧ 24 * j + 24 < 2 ^ 63) : Copied heap first dst main i :=
  h.spared writes fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact slots_apart ne wide

/-- A part of an object of the routine is such an object. -/
theorem part_owned {a : StackArea} {o : Word} {size : Nat} (own : GoOwned p H a I o size m)
    (j k : Nat) (fits : j + k ≤ size) : GoOwned p H a I (o + word j) k m where
  read := own.read.field j k fits
  write := own.write.field j k fits
  safe := own.safe.field j k fits
  off := own.off.field j k fits
  apart x mem := by
    have out := own.apart x mem
    have wide := own.read.1
    simp only [word]
    by_contra! inside
    have eq : x - o = x - (o + BitVec.ofNat 64 j) + BitVec.ofNat 64 j := by bv_omega
    rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat] at out
    omega

/-- The loop copies the headers from the top item downwards. -/
theorem get_loop (code : Linked p I start (Get.here, btcdAMD64GetStack)) (user : Canonical p)
    (tables : Opcodes p I start) (canonical : link.toNat < 2 ^ 47) (small : n < 2 ^ 31)
    (count : Source p H ⟨sp, depth, Get.layout.top⟩ first (stk + 8) 8 ∧
      readLE first (stk + 8) 8 = word n)
    (table : Source p H ⟨sp, depth, Get.layout.top⟩ first stk 8 ∧ readLE first stk 8 = main)
    (slots : Source p H ⟨sp, depth, Get.layout.top⟩ first main (24 * n))
    (free : ∀ i, i < 24 * n → ¬H.live first (dst + word i)) (j : Nat) :
    ∀ (i : Nat) (s : State), i + j = n →
      Kept p H Get.layout sp g depth I start first (Get.saved stk link n) cost s.mem →
      Runs (Get.here + 77) sp g s → s.regs 0 = dst → s.regs 1 = word i → s.regs 2 = stk →
      s.regs 6 = word n → GoOwned p H ⟨sp, depth, Get.layout.top⟩ I dst (24 * n) s.mem →
      (∀ x, j ≤ x → x < n → Copied s.mem first dst main x) →
      CheckedArrives p s fun u => Runs link (sp + 48) g u ∧
        (u.regs 0 = dst ∧ u.regs 3 = word n ∧ u.regs 1 = word n) ∧
        Kept p H Get.layout sp g depth I start first (Get.saved stk link n) cost u.mem ∧
        GoOwned p H ⟨sp, depth, Get.layout.top⟩ I dst (24 * n) u.mem ∧
        ∀ x, x < n → Copied u.mem first dst main x := by
  induction j with
  | zero =>
    intro i s eq k run r0 r1 _ r6 own copies
    obtain rfl : i = n := eq
    refine arrives_mono (Get.done k code user run r0 r1 r6 canonical) fun u ⟨run, at_, same⟩ => ?_
    rw [same]
    exact ⟨run, at_, k, own, fun x lt => copies x (Nat.zero_le _) lt⟩
  | succ j next =>
    intro i s eq k run r0 r1 r2 r6 own copies
    subst eq
    refine arrives_bind (Get.pass k code user tables run r0 r1 r2 r6 small count table
      ⟨slots.1.field (24 * j) 24 (by omega), slots.2.1.field (24 * j) 24 (by omega),
        slots.2.2.field (24 * j) 24 (by omega)⟩ (part_owned own (24 * j) 24 (by omega))
      fun x lt => ?_) fun t ⟨run, ⟨t0, t1, t2, t6⟩, k, writes, copy⟩ => ?_
    · rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact free _ (by omega)
    refine next (i + 1) t (by omega) k run t0 t1 t2 t6 ?_ fun x le lt => ?_
    · exact own.after ((part_owned own (24 * j) 24 (by omega)).own (C := writerAssert)
        (List.mem_singleton_self _) writes).grown
    rcases Nat.eq_or_lt_of_le le with rfl | lt'
    · exact copy
    exact (copies x lt' lt).other writes (by omega) (by omega)

/-- Every run returns a new array with the headers of the `n` items. -/
theorem get_run (enter : GoEnter p H depth 16 Get.here btcdAMD64GetStack I start s)
    (calls : Calls p lib H d fee) (image : Image p I start) (deep : 48 + d ≤ depth)
    (r0 : s.regs 0 = stk) (engine : Span p.readable stk 1) (small : n < 2 ^ 31)
    (count : Source p H ⟨s.regs 4, depth, 16⟩ s.mem (stk + 8) 8 ∧
      readLE s.mem (stk + 8) 8 = word n)
    (table : Source p H ⟨s.regs 4, depth, 16⟩ s.mem stk 8 ∧ readLE s.mem stk 8 = main)
    (slots : Source p H ⟨s.regs 4, depth, 16⟩ s.mem main (24 * n))
    (heap : H.charge (24 * n) ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ (t.regs 3 = word n ∧ t.regs 1 = word n) ∧
      New p H (t.regs 0) (24 * n) s.mem t.mem ∧
      (∀ x, x < n → Copied t.mem s.mem (t.regs 0) main x) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 8)] (H.charge (24 * n)) s.mem
        t.mem) s := by
  have user := image.user
  have code := image.code _ (show (btcdAMD64GetStackBase, btcdAMD64GetStack) ∈ texts by
    simp [texts])
  have make := image.code _ (show (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice) ∈ texts by
    simp [texts])
  have type := image.data _ (show (GoElement.bytes.base, GoElement.bytes.image) ∈ tables by
    simp [tables])
  have held := enter.frame.held
  have top : Get.layout.top ≤ 40 + 16 := by decide
  have fits : 40 + (8 + d) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Get.layout) (d := 8 + d) (rs := [])
    enter fits (by decide)
  have lower {x : Word} {k : Nat} (h : Source p H ⟨s.regs 4, depth, 16⟩ s.mem x k) :
      Source p H ⟨sp, 8 + d, Get.layout.top⟩ s.mem x k := by
    subst down
    exact h.callee (k := 40) held fits top
  refine .block (Get.enter b.kept code user (by omega) run r0 (user.read engine)
    (lower count.1) count.2 small) fun t ⟨m, k, at_, t0, t3, t1⟩ => ?_
  refine k.slice calls.slices at_ make le_rfl (by decide) type t0 t3 t1 le_rfl (by omega)
    (by change 0 + H.charge (24 * n) ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun u run k own fresh => ?_
  refine .block (Get.begin k code user run rfl) fun v ⟨run, ⟨v0, v1, v2, v6⟩, same⟩ => ?_
  rw [← same] at k own fresh
  refine .block (get_loop code user image.opcodes enter.canonical small
    ⟨lower count.1, count.2⟩ ⟨lower table.1, table.2⟩ (lower slots) fresh.free n 0 v
    (Nat.zero_add n) k run v0 v1 v2 v6 own fun x le lt => absurd lt (by omega))
    fun w ⟨run, ⟨w0, w3, w1⟩, k, own, copies⟩ => ?_
  have total := (b.turn k).weaken (more := H.charge (24 * n))
    (by change 0 + (0 + H.charge (24 * n)) ≤ _; omega)
  have ⟨back, effect⟩ := close total run
  rw [← w0] at own copies
  refine .done ⟨back, ⟨w3, w1⟩, New.of_owned own (w0 ▸ fresh.free), copies, effect⟩

end BtcLean.Impl.ISA.X86.PayToHash
