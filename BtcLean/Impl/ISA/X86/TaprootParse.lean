import BtcLean.Impl.ISA.X86.ErrorCalls
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.SchnorrCalls
import BtcLean.Impl.ISA.X86.TaprootStage

/-!
  # The parse step of a Taproot signature in btcd on x86-64

  parseTaprootSigAndPubKey parses the public key, selects the hash type by the
  length of the signature and parses the 64 bytes that remain. This module
  runs the instructions between its calls.

  Checked claims:
  * The code reads the last byte of a signature only if it has 65 bytes.
  * Every error path returns a type word that is not zero.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of parseTaprootSigAndPubKey. -/
abbrev parse : Word := btcdAMD64ParseTaprootSigAndPubKeyBase

/-- The parts of the stack that the function may change. -/
def parseArea : List (Nat × Nat) := [(0, 72), (72, 48)]

/-- The words that the function keeps. -/
abbrev split (link ptr len cap : Word) : Fields :=
  [(96, 8, ptr), (104, 8, len), (112, 8, cap), (64, 8, link)]

variable {p : Permissions} {H : GoHeap} {S sp g link ptr len cap : Word}
  {D depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields} {kind : UInt8}

/-- The state of the function with one control state. -/
abbrev InParse := ReadyIn 120 parseArea

/-- The function returned with the stack and the memory of `s`. -/
def Leaves (sp g link : Word) (s t : State) : Prop := Runs link (sp + 72) g t ∧ t.mem = s.mem

/-- The prologue saves the signature and passes the key on. -/
theorem parseEnter (user : Canonical p)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey))
    (h : GoLocals writerAssert p H ⟨S, D, 48⟩ g I start start [(0, 48)] [] 0 s.mem)
    (deep : 80 ≤ D) (call : Calls parse link S g s)
    (args : s.regs 7 = ptr ∧ s.regs 6 = len ∧ s.regs 8 = cap) :
    CheckedArrives p s fun u =>
      InParse p H (S - word 72) g (D - 72) I start start
        (Calls btcdAMD64SchnorrParsePubKeyBase (parse + 43) (S - word 72) g)
        (split link ptr len cap) 0 u ∧ u.regs 0 = s.regs 0 ∧
        u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have bp : S - 8 - 8 = S - word 72 + word 56 := by simp only [word]; bv_decide
  have base : S - word 72 + word 56 - 56 = S - word 72 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 72, D - 72, 120⟩ g I start start parseArea
      [(64, 8, link)] 0 s.mem := opened call h 72 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 56 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, base]
  refine put user (seat.forget (l' := [(64, 8, link)]) fun _ => .tail _) code 72 8
    (of_decide_eq_true rfl) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, args]
  refine put user (seat.forget (l' := [(64, 8, link)]) fun _ => .tail _) code 112 8
    (of_decide_eq_true rfl) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, args]
  refine put user seat code 104 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd, args]
  refine put user seat code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    ⟨.of (m := m5) (enters% run) (by decide), by exact seat.called (by omega)⟩, rfl, rfl, rfl⟩

/-- A key that does not parse ends the function with an error. -/
theorem parseKeyFail (user : Canonical p)
    (h : InParse p H sp g depth I start start (Runs (parse + 43) sp g) l cost s)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey)) (error : s.regs 3 ≠ 0)
    (at_ : (64, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Leaves sp g link s t ∧ t.regs 6 ≠ 0 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 64) 8 = link := h.know (64, 8, _) at_
  x86_block text
  rw [ite_eq_left (by simpa using error)]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 56) (by decide), h.get user (q := 64) (by decide),
    by erw [back]; exact canonical, ⟨⟨back, rfl, run.thread, run.low, run.high⟩, rfl⟩, error⟩

/-- After a good key the function selects the hash type by the length. -/
theorem parseShort (user : Canonical p)
    (h : InParse p H sp g depth I start start (Runs (parse + 43) sp g) (split link ptr len cap)
      cost s)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey)) (good : s.regs 3 = 0)
    (deep : 8 ≤ depth) (size : len = 64) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start
        (Calls btcdAMD64SchnorrSignatureParseBase (parse + 238) sp g)
        (split link ptr len cap) cost u ∧ u.regs 0 = ptr ∧ u.regs 3 = 64 ∧ u.regs 1 = cap := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (by field_mem)
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (by field_mem)
  have k3 : readLE s.mem (sp + 112) 8 = cap := h.know (112, 8, _) (by field_mem)
  subst size
  x86_block text
  rw [ite_eq_right (by rw [good]; decide)]
  x86_block text
  simp only [zeroAdd, run.stack, k2]
  refine ⟨h.get user (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, k1, k3]
  exact ⟨h.get user (by decide), h.get user (by decide), below user h.locals.frame deep,
    by dsimp only; decide, _, .refl,
    h.call deep (enters% run) (by decide), rfl, rfl, rfl⟩

/-- With 65 bytes and a hash type the function parses the first 64 bytes. -/
theorem parseLong (user : Canonical p)
    (h : InParse p H sp g depth I start start (Runs (parse + 43) sp g) (split link ptr len cap)
      cost s)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey)) (good : s.regs 3 = 0)
    (deep : 8 ≤ depth) (size : len = 65) (access : UserSpan p.readable (ptr + 64) 1)
    (byte : readLE s.mem (ptr + 64) 1 = kind.toBitVec.zeroExtend 64) (set : kind ≠ 0) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start
        (Calls btcdAMD64SchnorrSignatureParseBase (parse + 112) sp g)
        ((31, 1, kind.toBitVec.zeroExtend 64) :: split link ptr len cap) cost u ∧
        u.regs 0 = ptr ∧ u.regs 3 = 64 ∧ u.regs 1 = cap := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (by field_mem)
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (by field_mem)
  have nonzero : (kind.toBitVec.zeroExtend 64 : Word) ≠ 0 := fun eq => set (by
    have := congrArg (BitVec.truncate 8) eq
    exact UInt8.toBitVec_inj.mp (by simpa using this))
  subst size
  x86_block text
  rw [ite_eq_right (by rw [good]; decide)]
  x86_block text
  simp only [zeroAdd, run.stack, k2]
  refine ⟨h.get user (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  x86_block text
  simp only [zeroAdd, run.stack, k1, byte]
  refine ⟨h.get user (by decide), access, ?_⟩
  rw [ite_eq_right fun yes => nonzero (by bv_decide)]
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := kind.toBitVec.zeroExtend 64) user h.locals code 31 1 (of_decide_eq_true rfl)
    (by decide) (fun _ => by simp [readLE, storeLE]) fun m0 seat text => ?_
  have k3 : readLE m0 (sp + 112) 8 = cap := seat.holds (112, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, k3]
  exact ⟨h.get user (by decide), below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m0) (enters% run) (by decide), by exact seat.called deep⟩, rfl, rfl, rfl⟩

/-- A wrong length ends in the conversion of an error. -/
theorem parseLength (user : Canonical p)
    (h : InParse p H sp g depth I start start (Runs (parse + 43) sp g) (split link ptr len cap)
      cost s)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey)) (good : s.regs 3 = 0)
    (short : len ≠ 64) (long : len ≠ 65) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start (Runs (parse + 151) sp g) (split link ptr len cap)
        cost u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (by field_mem)
  x86_block text
  rw [ite_eq_right (by rw [good]; decide)]
  x86_block text
  simp only [zeroAdd, run.stack, k2]
  refine ⟨h.get user (by decide), ?_⟩
  rw [ite_eq_right (by simpa using short)]
  x86_block text
  rw [ite_eq_left (by simpa using long)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩

/-- A hash type of zero after 64 bytes ends in the same place. -/
theorem parseZero (user : Canonical p)
    (h : InParse p H sp g depth I start start (Runs (parse + 43) sp g) (split link ptr len cap)
      cost s)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey)) (good : s.regs 3 = 0)
    (size : len = 65) (access : UserSpan p.readable (ptr + 64) 1)
    (byte : readLE s.mem (ptr + 64) 1 = 0) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start (Runs (parse + 151) sp g) (split link ptr len cap)
        cost u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (by field_mem)
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (by field_mem)
  subst size
  x86_block text
  rw [ite_eq_right (by rw [good]; decide)]
  x86_block text
  simp only [zeroAdd, run.stack, k2]
  refine ⟨h.get user (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  x86_block text
  simp only [zeroAdd, run.stack, k1, byte]
  refine ⟨h.get user (by decide), access, ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩

/-- The function builds the error for a wrong length. -/
theorem parseError (user : Canonical p)
    (h : InParse p H sp g depth I start start (Runs (parse + 151) sp g) (split link ptr len cap)
      cost s) (deep : 8 ≤ depth)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey)) :
    CheckedArrives p s fun u =>
      InParse p H sp g depth I start start (Calls btcdAMD64ConvTBase (parse + 198) sp g)
        [(64, 8, link)] cost u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
        u.regs 3 = sp + word 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals.forget (l' := [(64, 8, link)]) (by simp)
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 32 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user (seat.forget fun _ => .tail _) code 40 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user (seat.forget fun _ => .tail _) code 48 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  have seat := seat.forget (l' := [(64, 8, link)]) fun _ => .tail _
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m2) (enters% run) (by decide), by exact seat.called deep⟩,
    by change _ + _ = _; decide, rfl⟩

/-- The error for a wrong length leaves the function. -/
theorem parseLeave (user : Canonical p)
    (h : InParse p H sp g depth I start start (Runs (parse + 198) sp g) l cost s)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey))
    (at_ : (64, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Leaves sp g link s t ∧ t.regs 6 ≠ 0 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 64) 8 = link := h.know (64, 8, _) at_
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 56) (by decide), h.get user (q := 64) (by decide),
    by erw [back]; exact canonical, ⟨⟨back, rfl, run.thread, run.low, run.high⟩, rfl⟩⟩

/-- The end of the function for a signature of 64 bytes. -/
theorem parseShortEnd (user : Canonical p)
    (h : InParse p H sp g depth I start start (Runs (parse + 238) sp g) (split link ptr len cap)
      cost s)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey))
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Leaves sp g link s t ∧
      if s.regs 0 = 0 then t.regs 0 = ptr ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧
        t.regs 7 = 0 ∧ t.regs 6 = 0 else t.regs 6 ≠ 0 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (by field_mem)
  have k2 : readLE s.mem (sp + 104) 8 = len := h.know (104, 8, _) (by field_mem)
  have k3 : readLE s.mem (sp + 112) 8 = cap := h.know (112, 8, _) (by field_mem)
  have back : readLE s.mem (sp + 64) 8 = link := h.know (64, 8, _) (by field_mem)
  x86_block text
  by_cases good : s.regs 0 = 0
  · rw [ite_eq_right (by rw [good]; decide)]
    x86_block text
    simp only [zeroAdd, run.stack, k1, k2, k3, good]
    exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
      h.get user (q := 56) (by decide), h.get user (q := 64) (by decide),
      by erw [back]; exact canonical, ⟨⟨back, rfl, run.thread, run.low, run.high⟩, rfl⟩, by simp⟩
  rw [ite_eq_left (by simpa using good)]
  x86_block text
  simp only [run.stack, good]
  exact ⟨h.get user (q := 56) (by decide), h.get user (q := 64) (by decide),
    by erw [back]; exact canonical, ⟨⟨back, rfl, run.thread, run.low, run.high⟩, rfl⟩, good⟩

/-- The end of the function for a signature with a hash type. -/
theorem parseLongEnd (user : Canonical p)
    (h : InParse p H sp g depth I start start (Runs (parse + 112) sp g)
      ((31, 1, kind.toBitVec.zeroExtend 64) :: split link ptr len cap) cost s)
    (code : Linked p I start (parse, btcdAMD64ParseTaprootSigAndPubKey))
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Leaves sp g link s t ∧
      if s.regs 0 = 0 then t.regs 0 = ptr ∧ t.regs 3 = 64 ∧ t.regs 1 = cap ∧
        t.regs 7 = kind.toBitVec.zeroExtend 64 ∧ t.regs 6 = 0 else t.regs 6 ≠ 0 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have k0 : readLE s.mem (sp + 31) 1 = _ := h.know (31, 1, _) (.head _)
  have k1 : readLE s.mem (sp + 96) 8 = ptr := h.know (96, 8, _) (by field_mem)
  have k3 : readLE s.mem (sp + 112) 8 = cap := h.know (112, 8, _) (by field_mem)
  have back : readLE s.mem (sp + 64) 8 = link := h.know (64, 8, _) (by field_mem)
  x86_block text
  by_cases good : s.regs 0 = 0
  · rw [ite_eq_right (by rw [good]; decide)]
    x86_block text
    simp only [zeroAdd, run.stack, k0]
    refine ⟨h.get user (by decide), ?_⟩
    x86_block text
    simp only [zeroAdd, run.stack, k1, k3, good]
    exact ⟨h.get user (by decide), h.get user (by decide),
      h.get user (q := 56) (by decide), h.get user (q := 64) (by decide),
      by erw [back]; exact canonical, ⟨⟨back, rfl, run.thread, run.low, run.high⟩, rfl⟩, by simp⟩
  rw [ite_eq_left (by simpa using good)]
  x86_block text
  simp only [run.stack, good]
  exact ⟨h.get user (q := 56) (by decide), h.get user (q := 64) (by decide),
    by erw [back]; exact canonical, ⟨⟨back, rfl, run.thread, run.low, run.high⟩, rfl⟩, good⟩

end BtcLean.Impl.ISA.X86.Taproot
