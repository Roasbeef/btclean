import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.RV64.ErrorCalls
import BtcLean.Impl.ISA.RV64.SchnorrCalls

/-!
  # The parse step of a Taproot signature in btcd on RV64

  parseTaprootSigAndPubKey parses the public key, selects the hash type by the
  length of the signature and parses the 64 bytes that remain. This module
  runs the instructions between its calls.

  Checked claims:
  * The code reads the last byte of a signature only if it has 65 bytes.
  * Every error path returns a type word that is not zero.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of parseTaprootSigAndPubKey. -/
abbrev parse : Word := btcdRV64ParseTaprootSigAndPubKeyBase

/-- The parts of the stack that the function may change. -/
def parseArea : List (Nat × Nat) := [(0, 64), (72, 48)]

/-- The words that the function keeps. -/
abbrev split (link ptr len cap : Word) : Fields :=
  [(96, 8, ptr), (104, 8, len), (112, 8, cap), (0, 8, link)]

variable {p : Permissions} {H : GoHeap} {S sp g link ptr len cap : Word}
  {D depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields} {kind : UInt8}

/-- The state of the function at one program counter. -/
abbrev InParse := ReadyIn 120 parseArea

/-- The function returned with the stack and the memory of `s`. -/
def Leaves (sp g link : Word) (s t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + 64 ∧ t.regs 27 = g ∧ t.mem = s.mem

/-- The prologue saves the signature and passes the key on. -/
theorem parseEnter (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey))
    (h : GoLocals writerAssert p H ⟨S, D, 56⟩ g I start start [(8, 48)] [] 0 s.mem)
    (deep : 64 ≤ D) (pc : s.pc = parse) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (args : s.regs 13 = ptr ∧ s.regs 14 = len ∧ s.regs 15 = cap) :
    CheckedArrives p s fun u =>
      InParse p H (S - word 64) g (D - 64) I start start btcdRV64SchnorrParsePubKeyBase
        (split link ptr len cap) 0 u ∧ u.regs 1 = parse + 60 ∧ u.regs 10 = s.regs 10 ∧
        u.regs 11 = s.regs 11 ∧ u.regs 12 = s.regs 12 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 64, D - 64, 120⟩ g I start start parseArea [] 0
      s.mem := h.deeper (k := 64) deep rfl
  have base : S + -64 = S - word 64 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  refine put seat code 72 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [args]
  refine put (seat.forget fun _ => .tail _) code 112 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [args]
  refine put seat code 104 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  simp only [args]
  refine put seat code 96 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide,
    rfl, rfl, rfl⟩

/-- A key that does not parse ends the function with an error. -/
theorem parseKeyFail (h : InParse p H sp g depth I start start (parse + 60) l cost s)
    (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey)) (error : s.regs 11 ≠ 0)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Leaves sp g link s t ∧ t.regs 14 ≠ 0 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  rw [ite_eq_left (by simpa using error)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, ⟨even, rfl, h.thread, rfl⟩, error⟩

/-- After a good key the function selects the hash type by the length. -/
theorem parseShort (h : InParse p H sp g depth I start start (parse + 60)
      (split link ptr len cap) cost s)
    (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey)) (good : s.regs 11 = 0)
    (size : len = 64) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start btcdRV64SchnorrSignatureParseBase
        (split link ptr len cap) cost u ∧ u.regs 1 = parse + 212 ∧ u.regs 10 = ptr ∧
        u.regs 11 = 64 ∧ u.regs 12 = cap := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (.head _)
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (.tail _ (.head _))
  have k3 : readLE s.mem (sp + 112) 8 = cap := h.know (112, 8, _) (.tail _ (.tail _ (.head _)))
  subst size
  rv_window text ex
  rw [ite_eq_right (by rw [good]; decide)]
  rv_window text ex
  simp only [h.stack, k2]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [h.stack, k1, k3]
  exact ⟨h.get (by decide), h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩, by change _ + _ = _; decide,
    rfl, rfl, rfl⟩

/-- With 65 bytes and a hash type the function parses the first 64 bytes. -/
theorem parseLong (h : InParse p H sp g depth I start start (parse + 60)
      (split link ptr len cap) cost s)
    (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey)) (good : s.regs 11 = 0)
    (size : len = 65) (access : DataAccess p.readable (ptr + 64) 1)
    (byte : readLE s.mem (ptr + 64) 1 = kind.toBitVec.zeroExtend 64) (set : kind ≠ 0) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start btcdRV64SchnorrSignatureParseBase
        ((39, 1, kind.toBitVec.zeroExtend 64) :: split link ptr len cap) cost u ∧
        u.regs 1 = parse + 108 ∧ u.regs 10 = ptr ∧ u.regs 11 = 64 ∧ u.regs 12 = cap := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (.head _)
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (.tail _ (.head _))
  have nonzero : (kind.toBitVec.zeroExtend 64 : Word) ≠ 0 := fun eq => set (by
    have := congrArg (BitVec.truncate 8) eq
    exact UInt8.toBitVec_inj.mp (by simpa using this))
  subst size
  rv_window text ex
  rw [ite_eq_right (by rw [good]; decide)]
  rv_window text ex
  simp only [h.stack, k2]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  rv_window text ex
  simp only [h.stack, k1, byte]
  refine ⟨h.get (by decide), access, ?_⟩
  rw [ite_eq_right (by simpa using nonzero)]
  rv_window text ex
  simp only [h.stack]
  refine put (x := kind.toBitVec.zeroExtend 64) h.locals code 39 1 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => by simp [readLE, storeLE]) fun m0 seat text => ?_
  have k3 : readLE m0 (sp + 112) 8 = cap :=
    seat.holds (112, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
  rv_window text ex
  simp only [h.stack, k3]
  exact ⟨h.get (by decide), _, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩,
    by change _ + _ = _; decide, rfl, rfl, rfl⟩

/-- A wrong length ends in the conversion of an error. -/
theorem parseLength (h : InParse p H sp g depth I start start (parse + 60)
      (split link ptr len cap) cost s)
    (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey)) (good : s.regs 11 = 0)
    (short : len ≠ 64) (long : len ≠ 65) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start (parse + 144) (split link ptr len cap) cost u := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (.tail _ (.head _))
  rv_window text ex
  rw [ite_eq_right (by rw [good]; decide)]
  rv_window text ex
  simp only [h.stack, k2]
  refine ⟨h.get (by decide), ?_⟩
  have apart {n : Word} (ne : len ≠ n) : len + -n ≠ 0 := fun eq => ne (by
    rwa [BitVec.add_neg_eq_sub, BitVec.sub_eq_iff_eq_add, show 0 + n = n from BitVec.zero_add n]
      at eq)
  rw [ite_eq_right (by simpa using apart short)]
  rv_window text ex
  rw [ite_eq_left (by simpa using apart long)]
  exact ⟨_, .refl, by dsimp only; decide, h.stack, h.thread, h.locals⟩

/-- A hash type of zero after 64 bytes ends in the same place. -/
theorem parseZero (h : InParse p H sp g depth I start start (parse + 60)
      (split link ptr len cap) cost s)
    (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey)) (good : s.regs 11 = 0)
    (size : len = 65) (access : DataAccess p.readable (ptr + 64) 1)
    (byte : readLE s.mem (ptr + 64) 1 = 0) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start (parse + 144) (split link ptr len cap) cost u := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (.head _)
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (.tail _ (.head _))
  subst size
  rv_window text ex
  rw [ite_eq_right (by rw [good]; decide)]
  rv_window text ex
  simp only [h.stack, k2]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  rv_window text ex
  simp only [h.stack, k1, byte]
  refine ⟨h.get (by decide), access, ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, by dsimp only; decide, h.stack, h.thread, h.locals⟩

/-- The function builds the error for a wrong length. -/
theorem parseError (h : InParse p H sp g depth I start start (parse + 144) (split link ptr len cap)
      cost s)
    (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey)) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start btcdRV64ConvTTrampolineBase [(0, 8, link)] cost u ∧
        u.regs 1 = parse + 178 ∧ u.regs 10 = btcdRV64ScriptErrorTypeBase ∧
        u.regs 11 = sp + word 40 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals.forget (l' := [(0, 8, link)]) (by simp)
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine put seat code 40 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put (seat.forget fun _ => .tail _) code 48 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put (seat.forget fun _ => .tail _) code 56 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget fun _ => .tail _⟩,
    by change _ + _ = _; decide, by change _ + _ = _; decide, congrArg (· + word 40) h.stack⟩

/-- The error for a wrong length leaves the function. -/
theorem parseLeave (h : InParse p H sp g depth I start start (parse + 178) l cost s)
    (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey))
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Leaves sp g link s t ∧ t.regs 14 ≠ 0 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, ⟨even, rfl, h.thread, rfl⟩, by decide⟩

/-- The end of the function for a signature of 64 bytes. -/
theorem parseShortEnd (h : InParse p H sp g depth I start start (parse + 212)
      (split link ptr len cap) cost s)
    (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey))
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Leaves sp g link s t ∧
      if s.regs 10 = 0 then t.regs 10 = ptr ∧ t.regs 11 = len ∧ t.regs 12 = cap ∧
        t.regs 13 = 0 ∧ t.regs 14 = 0 else t.regs 14 ≠ 0 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (.head _)
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (.tail _ (.head _))
  have k3 : readLE s.mem (sp + 112) 8 = cap := h.know (112, 8, _) (.tail _ (.tail _ (.head _)))
  obtain ⟨get, cell⟩ := h.linkGet (link := link) (.tail _ (.tail _ (.tail _ (.head _)))) (by decide)
  rv_window text ex
  by_cases good : s.regs 10 = 0
  · rw [ite_eq_right (by rw [good]; decide)]
    rv_window text ex
    simp only [h.stack, k1, k2, k3, cell, good]
    exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), get,
      ⟨even, rfl, h.thread, rfl⟩, by simp⟩
  rw [ite_eq_left (by simpa using good)]
  rv_window text ex
  simp only [h.stack, cell, good]
  exact ⟨get, ⟨even, rfl, h.thread, rfl⟩, good⟩

/-- The end of the function for a signature with a hash type. -/
theorem parseLongEnd (h : InParse p H sp g depth I start start (parse + 108)
      ((39, 1, kind.toBitVec.zeroExtend 64) :: split link ptr len cap) cost s)
    (code : Linked p I start (parse, btcdRV64ParseTaprootSigAndPubKey))
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Leaves sp g link s t ∧
      if s.regs 10 = 0 then t.regs 10 = ptr ∧ t.regs 11 = 64 ∧ t.regs 12 = cap ∧
        t.regs 13 = kind.toBitVec.zeroExtend 64 ∧ t.regs 14 = 0 else t.regs 14 ≠ 0 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k0 : readLE s.mem (sp + 39) 1 = _ := h.know (39, 1, _) (.head _)
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (.tail _ (.head _))
  have k3 : readLE s.mem (sp + 112) 8 = cap :=
    h.know (112, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨get, cell⟩ := h.linkGet (link := link)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
  rv_window text ex
  by_cases good : s.regs 10 = 0
  · rw [ite_eq_right (by rw [good]; decide)]
    rv_window text ex
    simp only [h.stack, k0]
    refine ⟨h.get (by decide), ?_⟩
    rv_window text ex
    simp only [h.stack, k1, k3, cell, good]
    exact ⟨h.get (by decide), h.get (by decide), get,
      ⟨even, rfl, h.thread, rfl⟩, by simp⟩
  rw [ite_eq_left (by simpa using good)]
  rv_window text ex
  simp only [h.stack, cell, good]
  exact ⟨get, ⟨even, rfl, h.thread, rfl⟩, good⟩

end BtcLean.Impl.ISA.RV64.Taproot
