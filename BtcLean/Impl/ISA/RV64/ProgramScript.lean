import BtcLean.Impl.ISA.RV64.LeafHash
import BtcLean.Impl.ISA.RV64.ProgramCalls

/-!
  # The blocks of payToPubKeyHashScript on RV64

  For a program of 20 bytes the function writes `DUP HASH160 DATA_20` to a new
  object, moves it to a larger array, appends the program there, and appends
  `EQUALVERIFY CHECKSIG` in a buffer of its frame.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn linkPut put)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change: its frame and the
spill slot of the program. -/
def scriptArea : List (Nat × Nat) := [(0, 144), (152, 8)]

/-- The linked address of the function. -/
abbrev pay : Word := btcdRV64PayToPubKeyHashScriptBase

/-- The state of the function in its frame. -/
abbrev InPay := ReadyIn 160 scriptArea

variable {p : Permissions} {H : GoHeap} {S sp g link src o arr : Word} {D depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

private theorem byte_store (m : Memory) (a v x : Word) :
    storeLE 1 m a v x = if x = a then v.truncate 8 else m x := by
  unfold storeLE
  by_cases same : x = a
  · simp [same]
  have : (x - a).toNat ≠ 0 := fun zero => same (by
    have h : x - a = 0 := BitVec.eq_of_toNat_eq (by simpa using zero)
    rw [← BitVec.sub_add_cancel x a, h]
    exact BitVec.zero_add a)
  rw [ite_eq_right (by omega), ite_eq_right same]

/-- One more byte behind the stored ones. -/
private theorem stored_push {b v : Word} {out : List UInt8} {m : Memory} (h : Stored b out m)
    (small : out.length < 2 ^ 63) :
    Stored b (out ++ [UInt8.ofBitVec (v.truncate 8)])
      (storeLE 1 m (b + word out.length) v) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  have same : b + word i = b + word out.length ↔ i = out.length := by
    refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
    have eq := congrArg BitVec.toNat (add_left_cancel eq)
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    omega
  rw [byte_store]
  by_cases last : i = out.length
  · subst last
    rw [ite_eq_left rfl, List.getElem_append_right (Nat.le_refl _)]
    simp
  · rw [ite_eq_right (fun h => last (same.mp h)), List.getElem_append_left (by omega)]
    exact h i (by omega)

/-- The function appends one byte to an object that it allocated. -/
theorem pokeObject {top n : Nat} {area : List (Nat × Nat)} {out : List UInt8} {m : Memory}
    {v pc : Word} {r : Nat → Word} {post : State → Prop}
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (linked : Linked p I start (pay, btcdRV64PayToPubKeyHashScript))
    (own : GoLocals.Fresh p H ⟨sp, depth, top⟩ I first m [(o, n)]) (held : Stored o out m)
    (fits : out.length < n) (small : n < 2 ^ 63)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost q →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first q [(o, n)] →
      Stored o (out ++ [UInt8.ofBitVec (v.truncate 8)]) q →
      Text.Mapped pay btcdRV64PayToPubKeyHashScript q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (o + word out.length) 1 ∧
      CheckedArrives p ⟨pc, r, storeLE 1 m (o + word out.length) v⟩ post := by
  have owned := (own _ (List.mem_singleton_self _)).1
  have writes : Changes [(o, n)] m (storeLE 1 m (o + word out.length) v) :=
    .store (List.mem_singleton_self _) (by omega) rfl _ _
  have next := h.object own writes
  refine ⟨⟨Nat.mod_one _, owned.write.field _ _ (by omega)⟩, run _ next (fun q one => ?_)
    (stored_push held (by omega)) (linked.now next.frame)⟩
  obtain rfl := List.mem_singleton.mp one
  exact ⟨owned.after (owned.own (C := writerAssert) (List.mem_singleton_self _) writes).grown,
    (own _ one).2⟩

/-- The function enters its frame and asks for the first object. -/
theorem payEnter (code : Linked p I start (pay, btcdRV64PayToPubKeyHashScript))
    (h : GoLocals writerAssert p H ⟨S, D, 16⟩ g I start first [(8, 8)] [] 0 s.mem)
    (deep : 144 ≤ D) (pc : s.pc = pay) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (from_ : s.regs 10 = src) (size : s.regs 11 = 20) :
    CheckedArrives p s fun u =>
      InPay p H (S - word 144) g (D - 144) I start first btcdRV64NewObjectTrampolineBase
        [(152, 8, src), (0, 8, link)] 0 u ∧
        u.regs 1 = pay + 62 ∧ u.regs 10 = btcdRV64Bytes3TypeBase := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 144, D - 144, 160⟩ g I start first scriptArea [] 0
      s.mem := h.deeper (k := 144) deep rfl
  have base : S + -144 = S - word 144 := (BitVec.sub_eq_add_neg _ _).symm
  have below : (S + -16).toNat = S.toNat - 16 := by
    rw [show S + -16 = S - word 16 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  simp only [from_]
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [size]
  rw [ite_eq_right (by decide)]
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide⟩

/-- The function writes the three opcodes and grows the slice. -/
theorem payHeader (code : Linked p I start (pay, btcdRV64PayToPubKeyHashScript))
    (h : InPay p H sp g depth I start first (pay + 62) l cost s) (arg : s.regs 10 = o)
    (own : GoLocals.Fresh p H ⟨sp, depth, 160⟩ I first s.mem [(o, 3)]) :
    CheckedArrives p s fun u =>
      InPay p H sp g depth I start first btcdRV64GrowSliceTrampolineBase l cost u ∧
        GoLocals.Fresh p H ⟨sp, depth, 160⟩ I first u.mem [(o, 3)] ∧
        Stored o [0x76, 0xa9, 0x14] u.mem ∧
        u.regs 1 = pay + 102 ∧ u.regs 10 = o ∧ u.regs 11 = 23 ∧ u.regs 12 = 3 ∧ u.regs 13 = 20 ∧
        u.regs 14 = btcdRV64ByteTypeBase := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have zero : o + word 0 = o := BitVec.add_zero _
  rv_window text ex
  simp only [arg]
  have first := pokeObject (out := []) (v := 118) h.locals code own (fun i hi => by cases hi)
    (by decide) (by decide) (pc := pay + 70) (r := Btcd.RiscV.put s.regs 5 118) (post := fun u =>
      InPay p H sp g depth I start first btcdRV64GrowSliceTrampolineBase l cost u ∧
        GoLocals.Fresh p H ⟨sp, depth, 160⟩ I first u.mem [(o, 3)] ∧
        Stored o [0x76, 0xa9, 0x14] u.mem ∧
        u.regs 1 = pay + 102 ∧ u.regs 10 = o ∧ u.regs 11 = 23 ∧ u.regs 12 = 3 ∧ u.regs 13 = 20 ∧
        u.regs 14 = btcdRV64ByteTypeBase)
  rw [show ([] : List UInt8).length = 0 from rfl, zero] at first
  refine first fun q0 seat own held text => ?_
  rv_window text ex
  simp only [arg]
  refine pokeObject seat code own held (by decide) (by decide) fun q1 seat own held text => ?_
  rv_window text ex
  simp only [arg]
  refine pokeObject seat code own held (by decide) (by decide) fun q2 seat own held text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, own, held,
    by change _ + _ = _; decide, arg, rfl, rfl, rfl, by change _ + _ = _; decide⟩

/-- The function moves the program behind the three opcodes. -/
theorem payMove (code : Linked p I start (pay, btcdRV64PayToPubKeyHashScript))
    (h : InPay p H sp g depth I start first (pay + 102) [(152, 8, src), (0, 8, link)] cost s)
    (arg : s.regs 10 = arr) (cap : s.regs 12 = 24) :
    CheckedArrives p s fun u =>
      InPay p H sp g depth I start first btcdRV64MemmoveTrampolineBase
        [(96, 8, 24), (136, 8, arr), (152, 8, src), (0, 8, link)] cost u ∧
        u.regs 1 = pay + 116 ∧ u.regs 10 = arr + word 3 ∧ u.regs 11 = src ∧
        u.regs 12 = word 20 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, arg]
  refine put h.locals code 136 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, cap]
  refine put seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  have at_ : readLE m1 (sp + 152) 8 = src := seat.holds (152, 8, _) (by simp)
  simp only [h.stack, at_]
  exact ⟨seat.frame.get (o := 152) (n := 8) (show Slot 160 152 8 by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide,
    congrArg (· + 3) arg, rfl, rfl⟩

/-- The function moves the slice to the buffer in its frame. -/
theorem payBuffer (code : Linked p I start (pay, btcdRV64PayToPubKeyHashScript))
    (h : InPay p H sp g depth I start first (pay + 116)
      [(96, 8, 24), (136, 8, arr), (152, 8, src), (0, 8, link)] cost s) :
    CheckedArrives p s fun u =>
      InPay p H sp g depth I start first btcdRV64GrowSliceBufTrampolineBase [(0, 8, link)] cost
        u ∧ u.mem = s.mem ∧
        u.regs 1 = pay + 160 ∧ u.regs 10 = arr ∧ u.regs 11 = 25 ∧ u.regs 12 = 24 ∧ u.regs 13 = 2 ∧
        u.regs 14 = btcdRV64ByteTypeBase ∧ u.regs 15 = sp + word 104 ∧ u.regs 16 = 32 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have room : readLE s.mem (sp + 96) 8 = 24 := h.know (96, 8, _) (by simp)
  have from_ : readLE s.mem (sp + 136) 8 = arr := h.know (136, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, room]
  refine ⟨h.get (q := 96) (k := 8) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [h.stack, from_]
  exact ⟨h.get (q := 136) (k := 8) (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.locals.forget (by simp)⟩, rfl,
    by change _ + _ = _; decide, rfl, rfl, rfl, rfl, by change _ + _ = _; decide,
    rfl, rfl⟩

/-- One more byte in the buffer of the frame. -/
private theorem pokeFrame {out : List UInt8} {m : Memory} {v pc : Word} {r : Nat → Word}
    {post : State → Prop}
    (h : GoLocals writerAssert p H ⟨sp, depth, 160⟩ g I start first scriptArea [(0, 8, link)]
      cost m)
    (linked : Linked p I start (pay, btcdRV64PayToPubKeyHashScript))
    (held : Stored (sp + word 104) out m) (fits : out.length < 32)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, 160⟩ g I start first scriptArea
        [(0, 8, link)] cost q →
      Stored (sp + word 104) (out ++ [UInt8.ofBitVec (v.truncate 8)]) q →
      Text.Mapped pay btcdRV64PayToPubKeyHashScript q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (sp + word 104 + word out.length) 1 ∧
      CheckedArrives p ⟨pc, r, storeLE 1 m (sp + word 104 + word out.length) v⟩ post := by
  have at_ : sp + word 104 + word out.length = sp + word (104 + out.length) := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) (BitVec.ofNat_add _ _).symm
  have stored := stored_push (v := v) held (by omega)
  have next := h.step (h.stored (104 + out.length) 1 v (by dsimp only; omega))
    (fun _ no => by cases no) (fun q mem => ?_) (fun q mem => ?_) fun q mem => ?_
  · rw [at_] at stored ⊢
    exact ⟨⟨Nat.mod_one _, h.frame.held.high h.frame.held.write (by dsimp only; omega)⟩,
      run _ next stored (linked.now next.frame)⟩
  · obtain rfl := List.mem_singleton.mp mem
    refine ⟨by dsimp only; decide, fun q one => ?_⟩
    obtain rfl := List.mem_singleton.mp one
    dsimp only
    omega
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨(0, 144), by simp [scriptArea], by dsimp only; omega⟩
  obtain rfl := List.mem_singleton.mp mem
  dsimp only
  omega

/-- The function appends the last two opcodes and copies the script to the
heap. -/
theorem payTail {out : List UInt8} (code : Linked p I start (pay, btcdRV64PayToPubKeyHashScript))
    (h : InPay p H sp g depth I start first (pay + 160) [(0, 8, link)] cost s)
    (arg : s.regs 10 = sp + word 104) (size : s.regs 11 = 25) (room : s.regs 12 = 32)
    (held : Stored (sp + word 104) out s.mem) (count : out.length = 23) :
    CheckedArrives p s fun u =>
      InPay p H sp g depth I start first btcdRV64MoveSliceNoScanTrampolineBase [(0, 8, link)] cost
        u ∧ Stored (sp + word 104) (out ++ [0x88, 0xac]) u.mem ∧
        u.regs 1 = pay + 214 ∧ u.regs 10 = 1 ∧ u.regs 11 = sp + word 104 ∧ u.regs 12 = 25 ∧
        u.regs 13 = 32 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [arg, size]
  have spot : (25 : Word) + (-2 + (sp + word 104)) = sp + word 104 + word out.length := by
    rw [count, word, word]
    bv_decide
  rw [spot]
  refine pokeFrame h.locals code held (by omega) fun q0 seat held text => ?_
  rv_window text ex
  have more : sp + (word 104 + (word out.length + 1)) =
      sp + word 104 + word (out ++ [UInt8.ofBitVec ((-120 : Word).truncate 8)]).length := by
    rw [List.length_append, List.length_singleton, BitVec.add_assoc, word, word, word,
      BitVec.ofNat_add]
    rfl
  rw [more]
  refine pokeFrame seat code held (by simp [count]) fun q1 seat held text => ?_
  rv_window text ex
  simp only [h.stack]
  have inside : sp + 144 - sp = 144 ∧ s.regs 10 - sp = 104 := by
    rw [arg, word]
    constructor <;> bv_decide
  rw [inside.1, inside.2, ite_eq_right (by decide)]
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by simpa using held,
    by change _ + _ = _; decide, rfl, arg, size, room⟩

/-- The function returns the copy and a nil error. -/
theorem payLeave (code : Linked p I start (pay, btcdRV64PayToPubKeyHashScript))
    (h : InPay p H sp g depth I start first (pay + 214) [(0, 8, link)] cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 144 ∧ u.regs 27 = g ∧
      u.regs 10 = s.regs 10 ∧ u.regs 11 = s.regs 11 ∧ u.regs 12 = s.regs 12 ∧ u.regs 13 = 0 ∧
      u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet (link := link) (List.mem_singleton_self _) (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
