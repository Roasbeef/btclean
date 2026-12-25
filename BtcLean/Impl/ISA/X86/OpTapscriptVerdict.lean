import BtcLean.Impl.ISA.X86.OpCheckSigBlocks
import BtcLean.Impl.ISA.X86.OpTapscriptBuild

/-!
  # The verdict of a tapscript signature check in btcd on x86-64

  The opcode moves the answer of the verify method to the common test of all
  signature checks. In tapscript a signature that is not empty must be valid,
  so the answer false is a script error there.

  Checked claims:
  * The opcode starts the copies of the constructor's result with an unchanged
    frame.
  * The answer of the verify method reaches the common test.
  * The answer false for a signature that is not empty is an error.
-/

namespace BtcLean.Impl.ISA.X86.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Tested)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : SigParse.Args} {sig : List UInt8}
  {area : List (Nat × Nat)}

/-- After the constructor the opcode starts the first copy of its result. -/
theorem copyStart (code : Linked p I start opText)
    (h : ReadyIn 1104 area p H sp g depth I start first (Runs (checkSig + 1221) sp g)
      (kept q link sig) cost s) :
    CheckedArrives p s fun u => u.mem = s.mem ∧
      Moving p H sp g depth I start s.mem q link sig (s.regs 0) (s.regs 3) 0 728 s.mem 1238 1289 0
        u := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text 1238
  simp only [zeroAdd, run.stack]
  exact ⟨by dsimp only; decide, _, .refl, rfl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
      seat.frame, .refl, seat.holds, seat.inside, seat.cached⟩, .zero, ⟨rfl, rfl⟩,
    (BitVec.add_zero sp).symm, rfl, rfl⟩

/-- The answer of the verify method reaches the common test. -/
theorem judge (user : Canonical p) (code : Linked p I start opText)
    (h : ReadyIn 1104 area p H sp g depth I start first (Runs (checkSig + 2331) sp g)
      (kept q link sig) cost s) :
    CheckedArrives p s fun u => u.mem = s.mem ∧
      Tested sp g q sig ((s.regs 0).truncate 8) u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have size : readLE s.mem (sp + 352) 8 = word sig.length :=
    h.locals.holds (352, 8, word sig.length) (by simp)
  have engine : readLE s.mem (sp + 1096) 8 = q.vm := h.locals.holds (1096, 8, q.vm) (by simp)
  x86_block text 2347
  simp only [zeroAdd, run.stack]
  exact ⟨h.get user (q := 352) (by decide), h.get user (q := 1096) (by decide),
    by dsimp only; decide, _, .refl, rfl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, size, engine⟩

/-- In tapscript a wrong signature that is not empty is an error, which the
opcode builds in its frame. -/
theorem refuse (user : Canonical p) (code : Linked p I start opText)
    (h : ReadyIn 1104 opArea p H sp g depth I start first (Tested sp g q sig 0) (kept q link sig)
      cost s) (engine : Tapscript (fun x => p.readable x ∧ I x) start q.vm x)
    (short : sig.length < 2 ^ 64) (signed : sig ≠ []) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (Calls btcdAMD64ConvTBase (checkSig + 2447) sp g)
        (kept q link sig) cost u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
        u.regs 3 = sp + word 1016 := by
  obtain ⟨run, bit, size, vm⟩ := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have context : readLE s.mem (q.vm + 424) 8 = x :=
    (seat.frame.read (engine.place.mono fun _ h => h.2)).trans engine.context
  have filled : word sig.length ≠ 0 := fun zero => signed ((empty_word short).mp zero)
  x86_block text
  simp only [bit]
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, vm, context]
  refine ⟨user.read (engine.place.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by simpa using engine.some)]
  x86_block text
  simp only [size]
  rw [ite_eq_left (by simpa using filled)]
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 1016 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := kept q link sig) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 1024 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := kept q link sig) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 1032 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := kept q link sig) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked seat deep (enters% run) (by decide), by change _ + _ = _; decide, rfl⟩

/-- The error of a wrong signature leaves the opcode. -/
theorem leaveRefusal (user : Canonical p) (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 2447) sp g) (kept q link sig) cost
      s) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + word 1064) g t ∧ t.regs 0 ≠ 0 ∧
      t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 1056) 8 = link := h.locals.holds (1056, 8, link) (by simp)
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 1048) (by decide), h.get user (q := 1056) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.OpTapscript
