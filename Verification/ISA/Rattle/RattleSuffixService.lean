import RattleSuffixRequest
import RattleReleaseService

/-!
  # The physical array size and response link

  The last request carries the allocated size in RSI. The verifier's
  capacity field must equal the sum of that size and the pointer in
  RDI, even if some of the allocated slots are unused.

  Checked claims:
  * Physical memory contains both the measured capacity and the link.
  * The installed service supplies the same reply as the checked loop.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle.FullSuffix

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open RV64.EngineWitness (separate)
open SpendImages (coreAMD64VerifyScriptBase)
open TokenizerImages (coreAMD64SizedDeleteBase)
open Tokenizer (word)
open Verify Verify.SequencePool
open Verify.SequencePool.Full (LastArray)
open VerifyWitness (sp resume)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array a : Word} {capacity : Nat} {pre call back : State}
  {initial q : Regs} {bias : Nat} {ram : Contents} {m : Memory}

private theorem readWord (h : Backs bias ram m) (span : UserSpan permissions.readable a 8) :
    ram.read 64 (List.range' (bias + a.toNat) 8) = readLE m a 8 := by
  have result := (h.bytes span).reply (by decide)
  rw [List.length_range'] at result
  exact result

/-- The processor supplies the actual allocated size and pointer. The
physical return word resumes at the guard and the saved verdict is zero. -/
def RequestObserved (array : Word) (capacity bias : Nat) (ram : Contents) (q : Regs) : Prop :=
  q.rip = coreAMD64SizedDeleteBase ∧ q.fs.base = 0x6000 ∧
  q.gpr.get .rdi = array ∧ q.gpr.get .rsi = word (24 * capacity) ∧ q.gpr.get .r12 = 0 ∧
  q.gpr.get .rsp = sp + 1864 ∧
  ram.read 64 (List.range' (bias + (q.gpr.get .rsp).toNat) 8) =
    coreAMD64VerifyScriptBase + 836 ∧
  ram.read 64 (List.range' (bias + (sp + 2000#64).toNat) 8) =
    q.gpr.get .rdi + q.gpr.get .rsi

/-- The processor arguments, link and capacity coincide with the checked
request for the array allocated while decoding the successful prefix. -/
theorem observed (h : LastArray flags array capacity pre call back)
    (start : Realizes true bias initial call ram q) :
    RequestObserved array capacity bias ram q := by
  obtain ⟨memory, _, _, pc, gprs, _, thread⟩ := start
  obtain ⟨site, tls, rsp, link, ptr, size, frame⟩ := h.request.2.1
  have di := (gprs .rdi (by decide)).trans ptr
  have si := (gprs .rsi (by decide)).trans size
  have stack := (gprs .rsp (by decide)).trans rsp
  refine ⟨pc.trans site, (thread rfl).1.trans (tls.trans h.tls), di, si,
    (gprs .r12 (by decide)).trans h.verdict, stack, ?_, ?_⟩
  · rw [stack]
    exact (readWord memory (readable (by decide))).trans link
  rw [di, si, readWord memory (readable (by decide))]
  exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans h.limit

/-- Every choice of reply flags realizes the same checked ABI response
with the physical link popped and no memory change. -/
theorem responded (h : LastArray flags array capacity pre call back)
    (start : Realizes true bias initial call ram q) (f : _root_.X86.Flags) :
    Realizes true bias initial back ram (arrayReply bias ram q f) := by
  obtain ⟨memory, controls, ordinary, _, same, _, fs⟩ := start
  have keep : Controls q (arrayReply bias ram q f) := rfl
  have stack : q.gpr.get .rsp = call.regs 4 := same .rsp (by decide)
  rw [resumed h]
  refine ⟨memory, controls.trans keep, keep.ordinary ordinary, ?_, ?_, unknown_flags _, fs⟩
  · change ram.read 64 (List.range' (bias + (q.gpr.get .rsp).toNat) 8) =
      readLE call.mem (call.regs 4) 8
    rw [stack, h.request.2.1.2.2.1]
    exact readWord memory (readable (by decide))
  intro g low
  simp only [arrayReply, Table.get_ofFn, stack, same g low, resume]
  cases g <;> rfl

#assert_axioms RequestObserved
#assert_axioms observed
#assert_axioms responded

end BtcLean.Impl.ISA.X86.Rattle.FullSuffix
