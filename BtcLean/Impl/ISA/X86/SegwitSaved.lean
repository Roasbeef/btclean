import BtcLean.Impl.ISA.X86.SegwitPrologue
import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.X86.SegwitSeat

/-!
  # The frame of the btcd BIP143 serializer after its prologue on x86-64

  The prologue saves its link, its two arguments and the captured values. The
  arguments go to the slots of the caller, which lie above the frame.

  Checked claims:
  * The frame holds every saved word, and the digest is still empty.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp g tab d w x : Word} {link : Word × Word}
  {depth cost k : Nat}
  {I : Word → Prop} {start first m heap : Memory} {l : Fields} {msg : List UInt8} {v : Args}

/-- The seat before the first store. -/
theorem Seat.begin (frame : GoFrame p H ⟨sp, depth, 208⟩ g I start m)
    (sink : GoSink p H ⟨sp, depth, 208⟩ I d msg m) (table : writerAssert.Table p H m tab)
    (cached : writerAssert.Cached p H m) : Seat p H sp g tab d depth I start m [] 0 msg m where
  frame := frame
  effect := .refl
  holds _ mem := by cases mem
  sink := sink
  table := table
  cached := cached

/-- One store to the frame or to the argument slots of the caller. -/
theorem Seat.save (h : Seat p H sp g tab d depth I start first l cost msg m) (off k : Nat)
    (avoid : Avoids l [(off, k)]) (inside : off + k ≤ 184 ∨ 192 ≤ off ∧ off + k ≤ 208)
    (value : readLE (storeLE k m (sp + word off) w) (sp + word off) k = x) :
    Seat p H sp g tab d depth I start first ((off, k, x) :: l) cost msg
      (storeLE k m (sp + word off) w) := by
  have fits : off + k ≤ 208 := by omega
  have change : Changes [(sp + word off, k)] m (storeLE k m (sp + word off) w) :=
    .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  have e := h.frame.own (C := writerAssert) (rs := [(sp + word off, k)]) fits
    ⟨_, List.mem_singleton_self _, .refl _⟩ change
  have wide : GoEffect p writerAssert H sp (area sp d) 0 m (storeLE k m (sp + word off) w) := by
    refine e.mono fun r one => ?_
    obtain rfl := List.mem_singleton.mp one
    rcases inside with low | ⟨low, high⟩
    · exact ⟨(sp, 184), .tail _ (.head _), off, rfl, low⟩
    refine ⟨(sp + 192, 16), .tail _ (.tail _ (.head _)), off - 192, ?_, by dsimp only; omega⟩
    dsimp only
    rw [BitVec.add_assoc]
    refine congrArg (sp + ·) (BitVec.eq_of_toNat_eq ?_)
    rw [word, word, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change _ = (192 + _) % _
    omega
  exact {
    frame := h.frame.after e fun y mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact h.frame.spare fits y mem
    effect := h.effect.trans wide
    holds := Holds.cons (q := (off, k, x)) (fun q mem =>
      ((h.frame.clear ((avoid q mem).2 _ (.head _)).2 (avoid q mem).1 fits).read_store m w).trans
        (h.holds q mem)) value
    sink := h.sink.after e (.single (h.sink.toGoOwned.frame h.frame fits))
    table := e.tables tab h.table
    cached := e.cached h.cached }

/-- A store to the frame is no change for the runtime. -/
theorem stored (h : Seat p H sp g tab d depth I start first l cost msg m) {off : Nat}
    {heap : Memory} (fits : off + 8 ≤ 208) (eq : heap = storeLE 8 m (sp + word off) w) :
    H.Grown 0 m heap := by
  rw [eq]
  exact (h.frame.own (C := writerAssert) (rs := [(sp + word off, 8)]) fits
    ⟨_, List.mem_singleton_self _, .refl _⟩
    (.store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _)).grown

private theorem type_small (v : Args) (m : Memory) (a : Word) :
    readLE (storeLE 4 m a (v.hashType.toBitVec.zeroExtend 64)) a 4 =
      v.hashType.toBitVec.zeroExtend 64 := by
  refine (RV64.slot_four _ _ _).trans ?_
  bv_decide

/-- The seat after the prologue. -/
theorem Seat.opened (h : Seat p H sp g tab d depth I start first [] cost msg m)
    (back : readLE m (sp + word 184) 8 = link.1) :
    Seat p H sp g tab d depth I start first (saved link tab d v) cost msg
      (opened m sp link.2 tab d v) := by
  have eight (m : Memory) (a w : Word) : readLE (storeLE 8 m a w) a 8 = w := Scan.read_eight _ _ _
  have s1 := h.know (184, 8, link.1) back
  have s2 := s1.save (w := link.2) 176 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  have s3 := s2.save (w := d) 200 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  have s4 := s3.save (w := tab) 192 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  have s5 := s4.save 52 4 (of_decide_eq_true rfl) (by decide) (type_small v _ _)
  have s6 := s5.save (w := v.tx) 104 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  have s7 := s6.save (w := v.script) 112 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  have s8 := s7.save (w := v.index) 80 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  have s9 := s8.save (w := v.hashes) 120 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  have s10 := s9.save (w := v.size) 64 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  have s11 := s10.save (w := v.cap) 72 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  have s12 := s11.save (w := v.amount) 88 8 (of_decide_eq_true rfl) (by decide) (eight _ _ _)
  refine s12.forget _ fun q mem => ?_
  simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

end BtcLean.Impl.ISA.X86.Segwit
