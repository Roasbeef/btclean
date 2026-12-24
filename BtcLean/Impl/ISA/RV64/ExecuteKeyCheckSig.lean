import BtcLean.Impl.ISA.RV64.ExecuteLockPush
import BtcLean.Impl.ISA.RV64.ExecuteDataEffects
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigStep
import BtcLean.Impl.ISA.Spend.ScriptAnswer

/-!
  # The RV64 engine runs a key script up to its OP_CHECKSIG

  The locking script is one data push followed by OP_CHECKSIG.

  Checked claims:
  * The key becomes the top item, above all items of the unlocking script.
  * The engine calls the opcode with its own fields unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word}
  {old vm pair script main alt ra data : Word} {s u : State} {live : Word → Prop}
  {d : Nat} {key : Script.Token} {capacity len sigCap : Word} {pk : List UInt8}

/-- From the first step of a key script, the engine pushes the key and then
calls opcodeCheckSig. -/
theorem PushReady.keyCheckSig
    (ready : PushReady live m old vm main ra (r 27) data 1 pk 0 capacity.toNat d 0 0 u)
    (locked : Locked vm pair out u.mem) (lock : Spend.KeyScript pk key)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (clearPair : Clear old pair 48) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (away : DisjointRead (dispatchBase old) 136 pair 48) (bound : d + 1 ≤ 1000) :
    ∃ step w, CheckedTrace p u w ∧
      AtCheckSig p live m old vm main ra (r 27) data 1 pk key.byteSize capacity.toNat (d + 1)
        1 0 step w ∧
      PushItem p live m old main data d 0 capacity.toNat key w.mem ∧
      PriorSlots main d u.mem w.mem ∧ Locked vm pair out w.mem := by
  obtain ⟨tail, rfl, parsed⟩ := lock.read
  have small := lock.length_le
  have engine := (returnedFrame success).engine
  have stack := pushStackOfReturn success env ctx free clear frame array
  have opcode := lock.2.2.1
  have kind : (1 ≤ key.opcode.toNat ∧ key.opcode.toNat ≤ 78) ∨ key = ⟨0, []⟩ := by
    by_cases zero : key.opcode = 0
    · right
      rw [zero] at parsed
      exact (Prod.mk.inj (Option.some.inj parsed)).1.symm
    · left
      have : key.opcode.toNat ≠ 0 := fun h => zero (UInt8.toNat_inj.mp h)
      omega
  obtain ⟨rest, -, v, push, after, item, prev, -, mid, effects, pushed⟩ :=
    ready.pushDataEffects (.inr rfl) success env images image ctx code dispatch table clear free
      frame array (by omega) (by omega) (by simp) lock.1 (by simpa using parsed) kind lock.2.2.2
  rw [Nat.zero_add] at rest after
  have length := congrArg List.length rest
  rw [List.length_drop, List.length_singleton] at length
  have inside : key.byteSize < (key.opcode :: tail).length := by omega
  have first : (key.opcode :: tail)[key.byteSize] = 172 := by
    have := List.drop_eq_getElem_cons inside
    rw [← rest] at this
    exact (List.cons.inj this).1.symm
  have held := pushed.locked locked effects success (stack.atDepth (by omega)) clear clearPair away
  obtain ⟨step, resume, next, prior, -, mem⟩ :=
    after.resumeEffect ctx env images image engine clear stack.away (by omega) inside bound
  obtain ⟨w, call, at_⟩ := next.checkSig (.inr rfl) success env images image ctx code dispatch
    table clear free frame array bound (by decide) (by omega) inside first
  have same : Locked vm pair out step.mem := by rw [mem]; exact held.ordinalStore _
  obtain ⟨⟨t, path, -, last⟩, -, arrived⟩ := id at_
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := path
  have through := post.2.2.2.2.2.2.2.2.2.2
  refine ⟨step, w, (push.trans resume).trans call, at_, ?_, ?_, ?_⟩
  · exact (item.keep prior (Nat.lt_succ_self d) next.kept).keep arrived.previous (by omega)
      arrived.kept
  · exact fun i hi off fits => ((arrived.previous i (by omega) off fits).trans
      (prior i (by omega) off fits)).trans (prev i hi off fits)
  · rw [last]
    exact same.charged through stack clear clearPair away

end BtcLean.Impl.ISA.RV64.Execute
