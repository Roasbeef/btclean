import BtcLean.Impl.ISA.X86.EngineWitnessHashOperands

/-!
  # The linked x86-64 key-hash push

  Checked claims:
  * The exact read at byte two pushes the 20-byte locking hash.
  * Dispatch returns to Step at cursor 23 and depth four with the
    earlier signature, key, and computed digest intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

/-- The locking script has two trailing instructions after the hash.
The actual push returns nil at Step +331 with both operands live. -/
def PushedHash (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (v out : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  (∃ call, ReadOpcode permissions v (child old) (window 0) 0x9000 pk
      2 25 ⟨20, h⟩ [136, 172] 2 2 call ∧
    Returns permissions call (· = out) ∧
    PushAfter permissions live m old (window 0) (window 2) 0x7318 0x5000
      0x9000 pk 2 25 3 ⟨20, h⟩ 2 2 v call out) ∧
  PushContext out.mem (window 0) 1 ∧ PushControl (window 0) v.mem out.mem ∧
  pk.drop 23 = [136, 172] ∧
  Input out.mem (window 0 + 176) 0x9000 btcdAMD64Slot btcdAMD64OpcodesBase
    btcdAMD64SuccessBase btcdAMD64Barrier pk 23 25 ∧
  HashOperands out.mem sig h signature key

/-- The checked dispatch consumes the original script slice and
retains the complete three-item prefix from the preceding call. -/
theorem HashOriginWith.push {arg : Word} {heap : Memory}
    (origin : HashOriginWith m i arg sig h heap)
    (ready : PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
      0x9000 1 (Script.payToPubKeyHashScript h) 2 25 3 2 2 v)
    (items : HashItems v.mem sig signature key)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : DispatchImages permissions live old m) (size : h.length = 20) :
    ∃ out, PushedHash m sig h signature key v out := by
  obtain ⟨_, _, _, _, ret, _⟩ := origin
  have clear := (objectsClear ret apart).1
  have away := (Split.callsAt _ _ _ _ _ ret).1
  obtain ⟨_, _, _, _, success⟩ := id ret
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have read : Script.Token.read ((Script.payToPubKeyHashScript h)[2]'ready.remaining.1)
      ((Script.payToPubKeyHashScript h).drop 3) = some (⟨20, h⟩, [136, 172]) := by
    simp only [keyHashEncoding size]
    exact readHash size
  obtain ⟨tail, _, call, path, before, out, trace, decoded, last, after⟩ :=
    PushReady.push (capacity := word 25) ready (.of success) env images image ctx code
      stackClear clear away (by decide) bound read (by dsimp only; decide)
      (show h.length ≤ 520 by omega)
  have kept := items.keep src ready.kept after.kept after.done.previous
    (after.done.frame path (by decide))
  have slot : DisjointRead (StackPush.slot (window 2) 3) 24 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have fields := after.done.fields path slot (Execute.separate clear) ready.context
  have next := after.done.next
  have width : 2 + (Script.Token.mk 20 h).byteSize = 23 := by
    simp [Script.Token.byteSize, Script.Token.lengthFieldSize, size]
  rw [width] at tail next
  exact ⟨out, ⟨call, path, ⟨before, out, trace, decoded, last, rfl⟩, after⟩,
    fields.1, fields.2, tail, next, kept.operands after.item size⟩

/-- The clear-flags path pushes the commitment over the key digest. -/
theorem HashOrigin.push {heap : Memory} (origin : HashOrigin m i sig h heap)
    (ready : PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
      0x9000 1 (Script.payToPubKeyHashScript h) 2 25 3 2 2 v)
    (items : HashItems v.mem sig signature key)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : DispatchImages permissions live old m) (size : h.length = 20) :
    ∃ out, PushedHash m sig h signature key v out :=
  HashOriginWith.push origin.clear ready items env images image src ctx code size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
