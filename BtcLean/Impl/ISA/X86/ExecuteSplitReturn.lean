import BtcLean.Impl.ISA.X86.ExecuteSplitPop

/-!
  # The x86-64 two-push verdict and public Execute return

  Checked claims:
  * A true top item returns nil.
  * A false top item requests the distinct evaluation error.
  * Both paths return to the public caller with depth one.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {sig : List UInt8} {first second : Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- After PopBool leaves one item, Execute checks the linked return
and boxes ErrEvalFalse precisely on the false branch. -/
theorem ObservedAt.finishTop {during : Word → Prop} {v : State} {truth : Bool}
    (obs : ObservedAt live m old fs vm (r 5) ra (r 14) (if truth then 1 else 0) 1 v)
    (run : ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t v)
    (reject : ∀ u, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t u →
      ObservedAt live m old fs vm (r 5) ra (r 14) 0 1 u →
      ∃ finalLive, RejectLive live finalLive old vm ∧ Runtime p respond finalLive u)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (link : ra.toNat < 2 ^ 47) :
    PushSequenceReturn p live respond m old fs vm (r 5) ra (r 14) t 2 truth := by
  have read := region ctx.access.layout.read env.read
  cases value : truth with
  | true =>
    rw [value, ite_eq_left rfl] at obs
    obtain ⟨before, endState, tail, decoded, last, accepted⟩ := obs.finish images checks read link
    exact ⟨during, before, endState, decoded, last, run.append tail, accepted⟩
  | false =>
    rw [value, ite_eq_right (by decide)] at obs
    obtain ⟨finalLive, protect, response⟩ := reject v run obs
    obtain ⟨u, box, result⟩ :=
      obs.box checks drop read (region ctx.access.layout.write env.write) free clear
        protect response
    obtain ⟨before, endState, tail, decoded, last, rejected⟩ :=
      result.finish images drop checks read link
    exact ⟨during, before, endState, decoded, last, finalLive, ⟨v, run, box.append tail⟩, rejected⟩

/-- The return carries the Boolean value of the locking payload alone.
On either path the public RET is checked and the depth is one. -/
theorem SplitStack.finish
    (done : SplitStack p live m old vm main (r 5) ra script sigCap (r 0) (r 1)
      sig pk first second t u w)
    (thread : t.regs 14 = r 14) (tls : t.fsBase = fs)
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (bound : pk.length ≤ 10000) (pos : 0 < second.data.length)
    (size : second.data.length ≤ 520) (link : ra.toNat < 2 ^ 47)
    (calls : PushSequenceCalls p live respond m old fs vm main (r 5) ra (r 14) t 2) :
    PushSequenceReturn p live respond m old fs vm (r 5) ra (r 14) t 2
      (Script.castToBool second.data) := by
  obtain ⟨during, regions, runtime, reject⟩ := calls
  obtain ⟨v, run, obs⟩ := done.observed thread tls h env images image ctx clear free outside
    drop checks regions runtime bound pos size
  exact obs.finishTop run reject env images ctx clear free drop checks link

end BtcLean.Impl.ISA.X86.Execute
