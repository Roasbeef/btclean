import RattleReleaseChain

/-!
  # The physical sized-delete request and response

  The CALL pushes the link and passes the measured array in RDI and
  its computed size in RSI. The existing external delete contract
  reads this link, advances RSP and preserves all user memory.

  Checked claims:
  * The physical limit, pointer and count describe the same allocation.
  * The actual registered service can resume from the physical link.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages (coreAMD64SizedDeleteBase)
open Verify Verify.SequencePool
open VerifyWitness (sp resume)

set_option maxRecDepth 65536

variable {ok : Bool} {pre call back : State} {array a : Word} {m : Memory}
  {initial q : Regs} {bias : Nat} {ram : Contents}

private theorem read_word (h : Backs bias ram m) (span : UserSpan permissions.readable a 8) :
    ram.read 64 (List.range' (bias + a.toNat) 8) = readLE m a 8 := by
  have word := (h.bytes span).reply (by decide)
  rw [List.length_range'] at word
  exact word

/-- The processor reaches the linked service with the array address,
size, saved answer and actual return link. The physical limit word
still equals the sum of the two arguments. -/
def ArrayObserved (ok : Bool) (array : Word) (bias : Nat) (ram : Contents) (q : Regs) : Prop :=
  q.rip = coreAMD64SizedDeleteBase ∧ q.fs.base = 0x6000 ∧
  q.gpr.get .rdi = array ∧ q.gpr.get .rsi = 96 ∧ q.gpr.get .r12 = Verify.answer ok ∧
  q.gpr.get .rsp = sp + 1864 ∧
  ram.read 64 (List.range' (bias + (q.gpr.get .rsp).toNat) 8) =
    coreAMD64VerifyScriptBase + 836 ∧
  ram.read 64 (List.range' (bias + (sp + 2000#64).toNat) 8) =
    q.gpr.get .rdi + q.gpr.get .rsi

/-- The actual Rattle arguments and physical words coincide with the
checked request, including the unchanged capacity and pushed link. -/
theorem ArrayCall.observed (h : ArrayCall ok array pre call back)
    (start : Realizes true bias initial call ram q) : ArrayObserved ok array bias ram q := by
  obtain ⟨memory, _, _, pc, gprs, _, thread⟩ := start
  obtain ⟨site, tls, rsp, link, ptr, size, frame⟩ := h.request.2.1
  have di := (gprs .rdi (by decide)).trans ptr
  have si := (gprs .rsi (by decide)).trans size
  have stack := (gprs .rsp (by decide)).trans rsp
  refine ⟨pc.trans site, (thread rfl).1.trans (tls.trans h.tls), di, si,
    (gprs .r12 (by decide)).trans h.verdict, stack, ?_, ?_⟩
  · rw [stack]
    exact (read_word memory (readable (by decide))).trans link
  rw [di, si, read_word memory (readable (by decide))]
  exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans h.limit

/-- The existing sized-delete service returns zero, pops the actual
link and leaves the other low registers unchanged. Only arithmetic
flags are arbitrary. The service does not write memory. -/
def arrayReply (bias : Nat) (ram : Contents) (q : Regs) (f : _root_.X86.Flags) : Regs :=
  { q with
    rip := ram.read 64 (List.range' (bias + (q.gpr.get .rsp).toNat) 8)
    gpr := .ofFn fun g =>
      if g.number = 0 then 0 else if g.number = 4 then q.gpr.get .rsp + 8 else q.gpr.get g
    flags := { f with df := q.flags.df } }

/-- The physical response is the installed service's exact linked
reply, preserving all byte memory and the processor control fields. -/
theorem ArrayCall.responded (h : ArrayCall ok array pre call back)
    (start : Realizes true bias initial call ram q) (f : _root_.X86.Flags) :
    Realizes true bias initial back ram (arrayReply bias ram q f) := by
  obtain ⟨memory, controls, ordinary, _, same, _, fs⟩ := start
  have keep : Controls q (arrayReply bias ram q f) := rfl
  have stack : q.gpr.get .rsp = call.regs 4 := same .rsp (by decide)
  rw [h.resumed]
  refine ⟨memory, controls.trans keep, keep.ordinary ordinary, ?_, ?_, unknown_flags _, fs⟩
  · change ram.read 64 (List.range' (bias + (q.gpr.get .rsp).toNat) 8) =
      readLE call.mem (call.regs 4) 8
    rw [stack, h.request.2.1.2.2.1]
    exact read_word memory (readable (by decide))
  intro g low
  simp only [arrayReply, Table.get_ofFn, stack, same g low, resume]
  cases g <;> rfl

#assert_axioms ArrayObserved
#assert_axioms ArrayCall.observed
#assert_axioms arrayReply
#assert_axioms ArrayCall.responded

end BtcLean.Impl.ISA.X86.Rattle
