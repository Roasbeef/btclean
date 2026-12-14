import BtcLean.Impl.ISA.X86.ExecuteDupDrop
import BtcLean.Impl.ISA.X86.ExecuteSplitReturn

/-!
  # Returning from a locking OP_DUP in x86-64 btcd

  The top slot aliases the inherited unlocking slice. Its header
  remains live across the alternate stack error conversion.

  Checked claims:
  * PopBool reads the duplicate of the actual unlocking payload.
  * Execute checks the public RET and returns ErrEvalFalse only
    when those bytes cast to false.
-/


namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {respond : State → Option State} {limit : Word} {first : Script.Token}

/-- From the locking Step, the charged OP_DUP dispatch, alternate
stack conversion and linked PopBool yield the original item's truth. -/
theorem DupAfter.finish
    (post : DupAfter live m old fs vm main (r 5) ra (r 14) (r 0) 1 [118] 0 (r 1).toNat
      0 0 0 (sliceBase script 0 sigCap.toNat first.opcode) (word first.data.length)
      (sliceCapacity 0 sigCap.toNat first.opcode) t u w)
    (path : CheckedTrace p t w)
    (item : PushItem p w.mem main script sig.length 0 sigCap.toNat 1 first)
    (plain : Plain t.mem vm 1) (clean : CleanOff t.mem vm)
    (src : ParseInput p live m old (r 14) script sigCap sig)
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) [118])
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (pos : 0 < first.data.length) (size : first.data.length ≤ 520) (link : ra.toNat < 2 ^ 47)
    (calls : PushSequenceCalls p live respond m old fs vm main (r 5) ra (r 14) t 2) :
    PushSequenceReturn p live respond m old fs vm (r 5) ra (r 14) t 2
      (Script.castToBool first.data) := by
  obtain ⟨during, regions, runtime, reject⟩ := calls
  have call := post.drop (returnedFrame h).engine env images ctx
  obtain ⟨idx, length, _, _, tap, _⟩ := post.context
  obtain ⟨_, _, marker, witness, _⟩ := plain
  have data : PushData live m old vm main (sliceBase script 0 sigCap.toNat first.opcode)
      (word first.data.length) (sliceCapacity 0 sigCap.toNat first.opcode) 1 1 w.mem :=
    ⟨⟨idx, length, post.control.2.1.trans marker, post.control.2.2.trans witness, tap⟩,
      by rw [CleanOff, post.control.1]; exact clean,
      post.back.2.2.2.2.2.2.2.2.2.2.1, item.header, post.kept⟩
  obtain ⟨v, via, cond⟩ :=
    data.lockingCondition post.saved path call h env images image ctx clear free outside
      drop regions runtime
  obtain ⟨_, z, scan, obs⟩ :=
    cond.scanTop item post.kept src h env image ctx clear free outside checks pos size
  exact obs.finishTop (via.append scan) reject env images ctx clear free drop checks link

end BtcLean.Impl.ISA.X86.Execute
