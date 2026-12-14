import BtcLean.Impl.ISA.RV64.ExecuteSplitDrop

/-!
  # Calling CheckErrorCondition with two occupied slots

  Checked claims:
  * Step returns done and nil to the loop after the second DropN.
  * Both slices reach the linked final condition test in order.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest pk : List UInt8} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

/-- CheckErrorCondition receives the same two-item main stack. -/
def SplitCondition (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra g script sigCap data cap : Word) (token next : Script.Token)
    (t : State) : Prop :=
  t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64ExecuteLoopBase + 60 ∧
  t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧ t.regs 11 = 1 ∧
  SplitStack p live m old vm main ra script sigCap data cap 2 token next t.mem

private theorem before {post : State → Prop} (path : CheckedTrace p s t)
    (after : CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨u, run, result⟩ := after
  exact ⟨u, path.trans run, result⟩

/-- The terminal Step returns to the loop, preserving both slot
headers independently of which script supplied the top. -/
theorem SplitStack.checkAt
    (h : SplitStack p live m old vm main ra script sigCap data cap 1 token next t.mem)
    (pc : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (clear : Clear old vm 440)
    (apart : DisjointRead vm 440 main (24 * 1003)) :
    CheckedArrives p t
      (SplitCondition p live m old vm main ra (r 27) script sigCap data cap token next) := by
  obtain ⟨loc, rs, heap⟩ := t
  dsimp only at pc top thread h
  subst loc
  have image := images.method.after h.kept
  have layout := ctx.access.layout
  have read := region layout.read env.read
  have align := aligned layout.read layout.aligned
  obtain ⟨_, ⟨addr, a, out⟩, path, _, last, dest, stack, tg, same, done, nil, _⟩ :=
    resumeStep image.1 image.2.1 (engine.apart image.2.2.1) read align
      engine.1.2.1 engine.2.1 engine.2.2.1 (separate clear).1
      top h.calls.2.2.1 h.plain.1 h.plain.2.1 h.plain.2.2.1 h.plain.2.2.2.1
      (by simpa using h.calls.1)
  dsimp only at dest stack tg same done nil
  subst addr out
  have state := h.finished engine clear apart
  have loop := images.loop.after state.kept
  have mapped := loop.1
  have ex := loop.2.1
  have saved := state.calls.2.2.2.2
  apply before (path.tail last)
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [done, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, BitVec.add_assoc, show (256 : Word) + 32 = 288 from rfl, saved]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, stack, tg.trans thread, rfl, rfl, state⟩

/-- The terminal Step returns to the loop, which calls the final
condition check with the original receiver and both payloads. -/
theorem SplitStack.check
    (h : SplitStack p live m old vm main ra script sigCap (r 10) (r 12) 1 token next t.mem)
    (pc : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (clear : Clear old vm 440)
    (apart : DisjointRead vm 440 main (24 * 1003)) :
    CheckedArrives p t
      (SplitCondition p live m old vm main ra (r 27) script sigCap (r 10) (r 12) token next) :=
  h.checkAt pc top thread engine env images ctx clear apart

end BtcLean.Impl.ISA.RV64.Execute
