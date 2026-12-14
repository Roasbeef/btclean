import BtcLean.Impl.ISA.RV64.EvalSplitRuntime

/-!
  # Returning one RV64 locking push above inherited items

  The reader starts empty. The main stack starts full, so insertion
  allocates twice the old slot count and releases the old array.

  Checked claims:
  * A complete nonempty data push above 1 to 999 inherited items
    returns success, retaining the earlier items below its payload.
  * The checked trace reaches the actual return after reader release.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- Starting a new interpreter on a full stack below the limit reads
one push at position zero, doubles capacity and returns the extended
stack after releasing the allocated reader. -/
theorem returns_splitPush
    (ctx : Context p live m r bias fn sp guard canary data stop (op :: tail))
    (prior : Inherited p live m r items array items.length)
    (room : items.length < 1000)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : SplitRuntime p live response (bias + coreRV64EvalScriptBase) fn sp items array
      token.data ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    let base := bias + coreRV64EvalScriptBase
    ∃ dest ptr back,
      SplitRun p live response base fn sp items array dest ptr token.data ⟨base, r, m⟩ back ∧
      Returns p back
        (Success p live r sp dest (2 * items.length) (items ++ [(ptr, token.data)]) m) := by
  obtain ⟨buf, t, read, pc, ok, opcode, vec, state⟩ :=
    ctx.firstWithStack prior parse pos runtime.reader
  have src : Source p live sp stop r m data (op :: tail) :=
    ⟨ctx.prog.view, ctx.env.script, ctx.readable, ctx.prog.reader.script.1,
      ctx.prog.script, ctx.away⟩
  have suffix := src.drop parse
  have member : token ∈ Script.Token.readAll (op :: tail) := by
    rw [Script.Token.readAll_of_read_some parse]
    simp
  obtain ⟨dest, capacity, ptr, u, path, location, after⟩ :=
    state.insert ctx pc ok opcode vec (le_refl _) room (Nat.zero_le _) suffix parse member pos
      bound (runtime.place buf t read pc state.stack.reader)
  have size : capacity = 2 * items.length := by
    obtain ⟨_, insertion, _⟩ := path
    rw [ite_eq_left rfl] at insertion
    exact insertion.1
  subst capacity
  have endAt := suffix.view.empty.mpr rfl
  rw [← endAt] at after
  rw [nextPC, ite_eq_left rfl] at location
  obtain ⟨back, release, result⟩ := finishAt ctx after location
    (runtime.release buf t dest ptr u read path location after.stack)
  exact ⟨dest, ptr, back, ⟨buf, t, u, read, path, location, release⟩, result⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
