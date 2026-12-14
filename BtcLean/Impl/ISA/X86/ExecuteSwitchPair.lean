import BtcLean.Impl.ISA.X86.ExecuteSwitchDup
import BtcLean.Impl.ISA.X86.ExecuteDupAgain

/-!
  # Two unlocking pushes and the locking OP_DUP on x86-64

  Checked claims:
  * The old and duplicated headers point to the two original
    scriptSig payloads at the Step immediately following OP_DUP.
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

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)

/-- After two unlocking pushes and OP_DUP, the next locking Step
has depth three, cursor and charge one, and the original first
payload below two references to the second payload. -/
theorem executePairDup {signature key : Script.Token}
    (ret : Returned p live respond old fs vm pair main alt r f m script (word bytes.length)
      sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) (118 :: pk))
    (code : DispatchImages p live old m)
    (helper : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (deep : DupFrame p live old vm main 1003)
    (room : (readLE m (r 14 + 16) 8).toNat < (dupBase (child old) + 128).toNat)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (regions : SwitchLive live protect old vm pair main)
    (occupied : Span protect main 48)
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes [signature, key]) (nextByte : 0 < pk.length)
    (length : r 3 = word (118 :: pk).length) (small : (118 :: pk).length ≤ 10000)
    (parsed : Spend.Parses (118 :: pk)) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) v ∧
      PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 (118 :: pk) 0 (r 1).toNat
        2 0 0 v ∧
      PushItems p v.mem main script bytes.length sigCap.toNat [signature, key] ∧
      CheckedArrives p v (fun w =>
        PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 (118 :: pk) 1 (r 1).toNat
          3 1 1 w ∧
        PushItem p w.mem main script bytes.length 0 sigCap.toNat 0 signature ∧
        PushItem p w.mem main script bytes.length signature.byteSize sigCap.toNat 1 key ∧
        PushItem p w.mem main script bytes.length signature.byteSize sigCap.toNat 2 key ∧
        PushControl vm v.mem w.mem) := by
  obtain ⟨v, via, ready, before, suffix, u, read, _, t, path, _, last, after, items, copy⟩ :=
    executeSwitchDup (prior := [signature]) (token := key) ret env images image first second
      code helper deep room stack free apart outside drop regions occupied runtime clean nonempty
      bound seq (by simp) length small parsed
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  have engine := (returnedFrame h).engine
  have access := StepAccess.ofParseInput env images image second engine free clear
  have space : PushSpace p (child old) vm main (r 0) (118 :: pk).length 2 1003 :=
    { PushSpace.ofReturned h env image second outside with room := by decide }
  obtain ⟨_, w, run, step, control, slots⟩ :=
    after.again access space engine free images (by simp) small (by simp [nextByte]) suffix
  have kept := items.keep first after.kept step.kept
    (fun off k fits => slots off k (by simp at fits ⊢; omega))
  have final := copy.keep first after.kept step.kept slots
  exact ⟨v, via, ready, before, by rw [ready.entry.1]; decide, w,
    (read.trace.trans (path.tail last)).trans run,
    step, kept 0 (by simp), by simpa [pushWidth] using kept.lastSlot,
    by simpa [pushWidth] using final, control⟩

end BtcLean.Impl.ISA.X86.Execute
