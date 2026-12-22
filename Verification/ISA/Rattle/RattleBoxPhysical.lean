import RattleBoxReply

/-!
  # Realizing the external conversion model on physical memory

  A request supplies the observed physical stack and registers.
  The existing effect copies the source bytes, spills two arguments
  and allows arbitrary private scratch. The response preserves the
  other processor fields. No runtime instructions are assumed to run.

  Checked claims:
  * The physical response realizes the linked conversion service.
  * Bytes outside the user image and all processor controls stay fixed.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}
variable {flags : BtcLean.Script.Flags} {sig : List UInt8}
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (EncodingReturned)

open BtcLean.Impl.ISA.Spend (PushSequence)
open BtcLean.Impl.ISA.RV64.EngineWitness (live old window separate outside)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {i : Nat} {signature key : BtcLean.Script.Token} {method : UInt8}
  {a u v : State}

open BtcLean.Impl.ISA.Spend (DerFailure)
open BtcLean.Impl.ISA.X86.Execute (derOffset)

open BtcLean.Impl.ISA.Tokenizer (errorType)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Execute (derLink)
open BtcLean.Impl.ISA.Spend.DerFailure (localError)

variable {fault : DerFailure} {z c : State}

variable {scratch : Memory} {back y : State}

open BtcLean.Impl.ISA.RV64.EngineWitness (copyError)
open BtcLean.Impl.ISA.Spend.DerFailure (effect arguments)
open BtcLean.Impl.ISA.X86.EngineWitness (resume)

variable {bias : Nat} {ram : Contents} {initial q : Regs}

/-- Read the service's virtual user bytes from the translated RAM. -/
def serviceBytes (bias : Nat) (ram : Contents) : Memory :=
  fun a => ram.get (bias + a.toNat)

/-- Apply the conversion effect to the observed bytes and actual
argument registers, retaining all RAM outside user space. -/
def replyRam (bias : Nat) (ram : Contents) (q : Regs) (scratch : Memory) : Contents :=
  let copy := copyError (serviceBytes bias ram) (q.gpr.get .rbx) (window 5)
  let update := effect (q.gpr.get .rsp) (q.gpr.get .rax) (q.gpr.get .rbx) scratch copy
  .ofFn fun n =>
    if bias ≤ n ∧ n < bias + 2 ^ 47 then update (BitVec.ofNat 64 (n - bias))
    else ram.get n

/-- The service leaves all bytes outside the translated user image unchanged. -/
theorem replyRam_outside (n : Nat) (outside : ¬(bias ≤ n ∧ n < bias + 2 ^ 47)) :
    (replyRam bias ram q scratch).get n = ram.get n := by
  simp only [replyRam, Table.get_ofFn, ite_eq_right outside]

/-- The responder reads the actual stack link, restores the caller
stack, returns its allocation and poisons the other volatile GPRs.
The response can choose arbitrary arithmetic flags. -/
def replyRegs (bias : Nat) (ram : Contents) (q : Regs) (f : _root_.X86.Flags) : Regs :=
  { q with
    rip := ramWord bias ram (q.gpr.get .rsp)
    gpr := .ofFn fun g =>
      if g.number < 16 then
        match g.number with
        | 0 => window 5
        | 4 => q.gpr.get .rsp + 8
        | 5 | 14 => q.gpr.get g
        | _ => 0xdead
      else q.gpr.get g
    flags := {f with df := q.flags.df} }

private theorem copy_same (memory : Backs bias ram m) (a src : Word)
    (span : UserSpan permissions.readable src 24) (user : a.toNat < 2 ^ 47) :
    copyError (serviceBytes bias ram) src (window 5) a = copyError m src (window 5) a := by
  unfold copyError
  split
  · rename_i hi
    apply memory
    simpa using (span.2 _ hi).1
  exact memory a user

/-- Applying the existing conversion effect to physical bytes yields
the exact byte memory attached to the linked service's reply. -/
theorem replyRam_backs (reply : DerReply fault scratch z c back)
    (memory : Backs bias ram c.mem) (same : SameGprs c q) :
    Backs bias (replyRam bias ram q scratch) back.mem := by
  intro a user
  have frame := (same .rsp (by decide)).trans reply.box.stack
  have ax : q.gpr.get .rax = c.regs 0 := same .rax (by decide)
  have bx : q.gpr.get .rbx = c.regs 3 := same .rbx (by decide)
  rw [reply.result]
  simp only [replyRam, frame, ax, bx, Table.get_ofFn, Nat.le_add_right, Nat.add_lt_add_iff_left,
    user, and_self, ite_true, Nat.add_sub_cancel_left, BitVec.ofNat_toNat, BitVec.setWidth_eq, resume,
    effect, arguments, storeLE, copy_same memory a (c.regs 3) reply.box.fields.1 user]

private theorem reply_gprs (reply : DerReply fault scratch z c back)
    (same : SameGprs c q) (f : _root_.X86.Flags) :
    SameGprs back (replyRegs bias ram q f) := by
  intro g low
  have top : q.gpr.get .rsp = c.regs 4 := same .rsp (by decide)
  rw [reply.result]
  simp only [replyRegs, Table.get_ofFn, low, ite_true, top, same g low, resume]
  cases g <;> rfl

/-- An actual physical request, arbitrary scratch and arbitrary
arithmetic flags suffice to resume the original processor at the
linked reply, with every unrelated processor field unchanged. -/
theorem realize_reply (reply : DerReply fault scratch z c back)
    (start : Realizes false bias initial c ram q) (f : _root_.X86.Flags) :
    Realizes false bias initial back (replyRam bias ram q scratch) (replyRegs bias ram q f) := by
  obtain ⟨memory, controls, ordinary, _, same, _⟩ := start
  have keep : Controls q (replyRegs bias ram q f) := rfl
  refine ⟨replyRam_backs reply memory same, controls.trans keep, keep.ordinary ordinary, ?_,
    reply_gprs reply same f, ?_, by intro h; contradiction⟩
  · rw [reply.result]
    change ramWord bias ram (q.gpr.get .rsp) = readLE c.mem (c.regs 4) 8
    rw [show q.gpr.get .rsp = c.regs 4 from same .rsp (by decide)]
    exact memory.word reply.link
  rw [reply.result]
  exact unknown_flags _

#assert_axioms replyRam_outside
#assert_axioms replyRam_backs
#assert_axioms realize_reply

end BtcLean.Impl.ISA.X86.Rattle
