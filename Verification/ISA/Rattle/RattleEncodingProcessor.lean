import RattleEncodingConsensus

/-!
  # The Script encoding decision at the Rattle processor interface

  The measured argument contains the full nonempty signature. The
  receiver holds the consensus word. The x86-64 body length excludes
  the last hash-type byte. A processor run starts at the receiver
  load and stops at one of two nil epilogues or an error constructor.

  Checked claims:
  * The final RIP identifies the result of Script.Interpreter.checkSignatureEncoding.
  * Both tested dialects have the same checked count and endpoint.
  * The physical byte image, verification flags and caller frame survive.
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

open _root_.X86.Decode (Dialect)

variable {sig : List UInt8} {flags : BtcLean.Script.Flags} {n : Nat}

/-- At the selected branch the entire user array and original caller
frame remain intact. RDX holds the verification word from the receiver. -/
def ObservedEncoding (flags : BtcLean.Script.Flags) (sig : List UInt8)
    (r : Nat → Word) (m : Memory) (bias : Nat) (out : Contents) (q : Regs) : Prop :=
  EncodingBranches flags sig q.rip ∧ Backs bias out m ∧
    q.gpr.get .rdx = Spend.btcdFlagArgument flags ∧ q.gpr.get .rsp = r 4 ∧
    q.gpr.get .rbp = r 5 ∧ q.gpr.get .r14 = r 14

/-- The x86-64 encoding checks select the Script interpreter's success
or DER error from every matching receiver and nonempty measured push.
All processor choices agree. At least one outcome exists per tested
dialect, physical bias and initial flag assignment. -/
theorem btcd_signature_encoding
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (receiver : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (loaded : readLE m (r 0) 4 = Spend.btcdFlagArgument flags)
    (bytes : Eval.Strict.Bytes p m (r 3) sig) (len : sig.length = n + 1)
    (size : r 1 = word n) (small : n < 2 ^ 63) :
    let s : State := ⟨btcdAMD64CheckSignatureEncodingBase + 23, r, .unknown, m, fs⟩
    ∃ k t, CheckedTrace p s t ∧ EncodingFrame (withFlags m r) m fs t ∧
      EncodingBranches flags sig t.pc ∧
      ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
        ∀ initial : _root_.X86.Flags,
          let observed := fun out q =>
            Realizes false bias (entryRegs s initial) t out q ∧
            ObservedEncoding flags sig r m bias out q
          RamRun bias observed (ramImage bias m) (cycles d.cpu k (entryRegs s initial)) ∧
            ∃ out q, observed out q := by
  have start := signature_consensus (f := .unknown) (fs := fs)
    mapped ex receiver aligned loaded bytes len size small
  obtain ⟨k, t, trace, ⟨frame, branches⟩, run⟩ := start.concrete rfl
  intro s
  refine ⟨k, t, trace, frame, branches, ?_⟩
  intro d bias dial page initial observed
  have execution : RamRun bias observed (ramImage bias m)
      (cycles d.cpu k (entryRegs s initial)) := by
    apply (run dial page initial).1.mono
    intro out q reply
    refine ⟨reply, ?_⟩
    obtain ⟨back, _, _, ip, regs, _⟩ := reply
    have keep := frame.2.2
    refine ⟨ip.symm ▸ branches, frame.1 ▸ back, ?_, ?_, ?_, ?_⟩
    · exact (regs .rdx (by decide)).trans
        ((keep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (receiver_flags loaded))
    · exact (regs .rsp (by decide)).trans (keep 4 (by decide) (by decide) (by decide)
        (by decide) (by decide))
    · exact (regs .rbp (by decide)).trans (keep 5 (by decide) (by decide) (by decide)
        (by decide) (by decide))
    exact (regs .r14 (by decide)).trans (keep 14 (by decide) (by decide) (by decide)
      (by decide) (by decide))
  exact ⟨execution, execution.result⟩

#assert_axioms btcd_signature_encoding

end BtcLean.Impl.ISA.X86.Rattle
