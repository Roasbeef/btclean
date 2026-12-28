import BtcLean.Impl.ISA.X86.WireEncode
import BtcLean.Impl.ISA.X86.WireTag

/-!
  # The blocks of the sighash callback on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Wire.Closure

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64CalcSignatureHashFuncBase

/-- The frame of the routine and its two argument slots. -/
abbrev layout : Layout := ⟨64, 16⟩

/-- The closure at `c` captured the transaction and the hash type. -/
def Captured (start : Memory) (c tx : Word) (mode : BitVec 32) : Prop :=
  readLE start (c + 8) 8 = tx ∧ (readLE start (c + 16) 4).truncate 32 = mode

variable {p : Permissions} {H : GoHeap} {sp g tab digest c tx link : Word} {depth : Nat}
  {I : Word → Prop} {start : Memory} {mode : BitVec 32} {s : State}

/-- The routine calls btcEncode with the captured transaction. -/
theorem encode (h : Kept p H layout sp g depth I start s.mem [(64, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 64) g s) (r0 : s.regs 0 = tab)
    (r3 : s.regs 3 = digest) (r2 : s.regs 2 = c)
    (record : Span (fun x => p.readable x ∧ I x) c 20) (captured : Captured start c tx mode) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(48, 4, mode.zeroExtend 64), (72, 8, tab),
        (80, 8, digest), (64, 8, link)] 0 m ∧
      Enters btcdAMD64TxEncodeBase (here + 60) sp g m u ∧ Encode.Args tx tab digest u := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 64 56 [(64, 8, link)]
  simp only [r3]
  go_put user code k text 80 8 digest rfl
  go_step text run [r0]
  go_put user code k text 72 8 tab rfl
  have source : readLE _ (c + 8) 8 = tx :=
    (k.frame.read ((record.field 8 8 (by decide)).mono fun _ h => h.2)).trans captured.1
  have kind : (readLE _ (c + 16) 4).truncate 32 = mode := (congrArg (BitVec.truncate 32)
    (k.frame.read ((record.field 16 4 (by decide)).mono fun _ h => h.2))).trans captured.2
  go_step text run [r2, source, kind]
  refine ⟨user.read ((record.field 8 8 (by decide)).mono fun _ h => h.1),
    user.read ((record.field 16 4 (by decide)).mono fun _ h => h.1), ?_⟩
  go_half user code k text 48 mode
  go_step text run [r0, r3]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The routine passes a copy of the hash type to binary.Write. -/
theorem tag (h : Kept p H layout sp g depth I start s.mem [(48, 4, mode.zeroExtend 64),
      (72, 8, tab), (80, 8, digest), (64, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 60) sp g s) (ok : s.regs 0 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(52, 4, mode.zeroExtend 64), (64, 8, link)] 0 m ∧
      Enters btcdAMD64BinaryWriteBase (here + 118) sp g m u ∧
      Tag.Args btcdAMD64Uint32TypeBase tab digest (sp + word 52) u := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 48 4 (mode.zeroExtend 64)]
  refine ⟨k.get user 48 4 (by decide), ?_⟩
  rw [low_half]
  go_half user code k text 52 mode
  go_step text run [known% k 72 8 tab, known% k 80 8 digest]
  exact ⟨k.get user 72 8 (by decide), k.get user 80 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl, _, k.forget (List.forall_mem_cons.mpr
      ⟨by field_mem, List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩⟩),
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨rfl, rfl, show here + 3644096#64 = btcdAMD64LittleEndianITabBase by decide,
      show here + 8711744#64 = btcdAMD64ZeroBase by decide,
      show here + 2332800#64 = btcdAMD64Uint32TypeBase by decide, rfl⟩⟩

/-- The routine returns nil. -/
theorem leave (h : Kept p H layout sp g depth I start s.mem [(64, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHashFunc)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 118) sp g s) (ok : s.regs 0 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 72) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 64#64) 8 = link := k.holds (64, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_left (by decide)]
  go_step text run [link']
  exact ⟨k.get user 56 8 (by decide), k.get user 64 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.Wire.Closure
