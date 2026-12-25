import BtcLean.Impl.ISA.X86.ExecuteLocked
import BtcLean.Impl.ISA.X86.ExecuteCheckSigStep
import BtcLean.Impl.ISA.X86.ExecutePushAdvance
import BtcLean.Impl.ISA.Spend.KeyScriptToken

/-!
  # The x86-64 engine runs a key script up to its OP_CHECKSIG

  The locking script is one data push followed by OP_CHECKSIG.

  Checked claims:
  * The key becomes the top item, above all items of the unlocking script.
  * The engine calls the opcode with its own fields unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m out : Memory} {r : Nat → Word}
  {old fs vm pair script main alt ra data index capacity sigLen sigCap g bp ordinal : Word}
  {bytes pk : List UInt8} {pos cap d count : Nat} {byte : UInt8} {key : Script.Token}
  {s t u v w : State} {a : Word} {n : Nat} {dest linkPC : Word}

/-- The charged dispatch keeps every read outside the Step region, the
tokenizer and the operation count. -/
theorem AtCounted.kept_read
    (h : AtCounted live m old fs vm main bp ra g data index bytes pos cap d count
      ordinal byte t u w)
    (read : ReadOpcode p t (child old) vm data bytes pos cap ⟨byte, []⟩
      (bytes.drop (pos + 1)) ordinal (word count) u)
    (frame : DisjointRead (child old) 440 a n) (tok : DisjointRead (vm + 176) 88 a n)
    (charge : DisjointRead (vm + 376) 8 a n) : readLE w.mem a n = readLE t.mem a n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := h.handler
  rw [mem]
  exact (nopOutputAt_read (count + 1) (fun i hi => le_trans (by decide) (frame i hi)) charge
    u.mem).trans (read.kept frame tok)

/-- The path from a live OP_CHECKSIG to its handler keeps the fixed fields. -/
theorem CheckSigPath.locked
    (path : CheckSigPath p live m old fs vm main bp ra g data index bytes pos cap d count ordinal
      t v)
    (locked : Locked vm pair out t.mem) (deep : DupFrame p live old vm main 1003)
    (gap : DisjointRead (dupBase (child old)) 148 pair 48)
    (clear : Clear old vm 440) (headers : Clear old pair 48) : Locked vm pair out v.mem := by
  obtain ⟨u, w, read, -, at_, -, entry⟩ := path
  refine locked.after fun a n fixed => ?_
  rw [entry.memory]
  exact (((fixed.apart deep.engine gap).storeField 128 8 (by decide)).read_store _ _).trans
    (at_.kept_read read (fixed.apart (separate clear) (separate headers)) fixed.away.2.1
      fixed.away.2.2.2)

/-- From the first step of a key script, the engine pushes the key and then
calls opcodeCheckSig. -/
theorem PushReady.keyCheckSig
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk 0 capacity.toNat d 0 0 t)
    (locked : Locked vm pair out t.mem) (lock : Spend.KeyScript pk key)
    (h : Success p live old fs vm pair m r script sigLen sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) capacity pk)
    (code : DispatchImages p live old m) (free : StackClear live old)
    (clear : Clear old vm 440) (headers : Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (deep : DupFrame p live old vm main 1003)
    (gap : DisjointRead (dupBase (child old)) 148 pair 48) (depth : d + 1 ≤ 1000) :
    ∃ w v, CheckedTrace p t w ∧ PushControl vm t.mem w.mem ∧
      CheckSigPath p live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk key.byteSize
        capacity.toNat (d + 1) 0 1 w v ∧
      PushItem p v.mem main (r 0) pk.length 0 capacity.toNat d key ∧
      (∀ off n : Nat, off + n ≤ 24 * d →
        readLE v.mem (main + word off) n = readLE t.mem (main + word off) n) ∧
      Locked vm pair out v.mem := by
  have small := lock.length_le
  have size := lock.size
  obtain ⟨tail, rfl, parsed⟩ := id lock.read
  obtain ⟨-, valid, call, next, _, x, trace, -, last, after⟩ :=
    ready.pushData (.of h) env images image ctx code free clear outside (by omega) (by omega)
      (by simpa using parsed) lock.kind lock.2.2.2
  have engine := (returnedFrame h).engine
  have access := StepAccess.ofParseInput env images image ctx engine free clear
  have space : PushSpace p (child old) vm main (r 0) (key.opcode :: tail).length d 1003 :=
    { PushSpace.ofReturned (.of h) env image ctx outside with room := by omega }
  obtain ⟨addr, _, _, _, thread, tls, _⟩ := id ready.entry
  rw [← thread] at access
  obtain ⟨-, w, steps, mem, control, again, same⟩ :=
    after.done.nextStepFramed next access space engine free images after.saved after.err after.kept
      ready.context depth (by omega) valid (by simp)
  rw [thread, tls, Nat.zero_add] at again
  have inside : key.byteSize < (key.opcode :: tail).length := by omega
  have first : (key.opcode :: tail)[key.byteSize] = 172 := by
    have := next.suffix
    rw [Nat.zero_add, List.drop_eq_getElem_cons inside] at this
    exact (List.cons.inj this).1
  obtain ⟨-, v, path⟩ := again.checkSig (count := 0) (.of h) env images image ctx code free clear
    outside (by omega) (by decide) depth deep first
  have array := h.2.2.2.2.2.2.2.2.2.2.2.1.apart (returnedFrame h).array.protectedSpan
  have moved := (locked.pushed (after.done.frame next (by omega)) clear headers space.away
    array).pushed (mem ▸ PushFrame.again _ _ _ _ _) clear headers space.away array
  have entry := path.choose_spec.choose_spec.2.2.2.2
  have before := (after.done.fields next (space.away.storeField _ _ space.fits)
    (separate clear) ready.context).2
  refine ⟨w, v, (next.trace.trans (trace.tail last)).trans steps, before.trans control, path, ?_,
      ?_,
    path.locked moved deep gap clear headers⟩
  · exact (after.item.keep ctx after.kept again.kept same).keep ctx again.kept entry.kept
      entry.previous
  · exact fun off n fits => ((entry.previous off n (by omega)).trans
      (same off n (by omega))).trans (after.done.previous off n fits)

end BtcLean.Impl.ISA.X86.Execute
