import BtcLean.Impl.ISA.RV64.ExecutePushSequence
import BtcLean.Impl.ISA.RV64.ExecutePayloadObserve
import BtcLean.Impl.ISA.RV64.EngineWitnessSetupCall

/-!
  # The RV64 stack and engine at the end of a push sequence.

  The constructor supplies an unmarked engine with no witness
  program. The linked data pushes preserve its control fields
  and leave the new stack available to the remaining Step code.

  Checked claims:
  * The final stack check passes at each main depth up to 1,000.
  * With CLEANSTACK disabled at construction, the engine and each
    pushed slice have the expected values before DropN.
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
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
variable {out : Memory} {pk : List UInt8}

/-- The links, flags, stack slots and live inputs at the end of
the selected script. The script index changes as Step completes. -/
structure PushData (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra data index : Word) (n : Nat) (tokens : List Script.Token)
    (heap : Memory) : Prop where
  /-- The saved links and receiver are intact. -/
  calls : SavedCalls heap (base old) vm ra
  /-- The engine has no marked or witness program. -/
  plain : Plain heap vm index
  /-- The final check does not require exactly one item. -/
  clean : readLE heap (vm + 0) 4 &&& 32 = 0
  /-- The stack depth equals the number of pushed tokens. -/
  header : SliceAt heap (vm + 288) main (word tokens.length) 1003
  /-- Every stack slice retains the payload in the original script. -/
  items : PushItems p live m old main data n tokens heap
  /-- All protected inputs and images retain their original bytes. -/
  kept : Preserved live old 296 m heap

private theorem modelFlags (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) :
    let model := completed m vm pair script len cap r main alt
    readLE model (vm + 0) 4 = ((r 15).truncate 32).zeroExtend 64 ∧
    readLE model (vm + 82) 1 = 0 := by
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
  exact ⟨by simpa using stacksModel_flags vm pair len r main alt,
    stacksModel_unmarked vm pair len r main alt⟩

/-- The control fields of an unmarked constructor, including the
CLEANSTACK bit, agree with the fields after the last checked push. -/
theorem PushAfter.pushData
    (state : PushAfter live m old vm main ra g data index bytes bytes.length n
      tokens.length ordinal count t)
    (items : PushItems p live m old main data n tokens t.mem)
    (control : PushControl vm s.mem t.mem)
    (h : Success p live old vm pair m r script len sigCap main alt s)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (two : scriptCount index = 2 := by decide) :
    PushData p live m old vm main ra data index n tokens t.mem := by
  have model := (returnedFrame h).bytes
  obtain ⟨flags, mark⟩ := modelFlags m vm pair script len sigCap r main alt
  refine ⟨state.calls, ⟨state.fields.1, state.fields.2.1.trans two, ?_, ?_, state.fields.2.2.1⟩,
    ?_, state.header, items, state.kept⟩
  · exact control.2.1.trans ((model.read 82 1 (by decide)).trans mark)
  · exact control.2.2.trans ((model.read 392 8 (by decide)).trans (completed_noWitness ..))
  rw [control.1, model.read 0 4 (by decide), flags, clean]

/-- The last successful dispatch passes the depth and cursor
checks. Step increments the ordinal and calls DropN with zero. -/
theorem PushAfter.drop
    (h : PushAfter live m old vm main ra g data index bytes bytes.length capacity.toNat
      d ordinal count t)
    (ctx : ParseInput p live m old g data capacity bytes)
    (env : Setup p live old m) (images : Images p live old m)
    (engine : Allocated p live old vm 440) (size : bytes.length ≤ 10000) (bound : d ≤ 1000) :
    CheckedArrives p t (DropAt t.mem (base old) vm g (word ordinal + 1)) := by
  obtain ⟨pc, rs, out⟩ := t
  have addr : pc = btcdRV64EngineStepBase + 214 := h.pc
  subst pc
  have layout := ctx.access.layout
  have frame := region layout.read env.read
  have align := aligned layout.read layout.aligned
  have method := images.method.after h.kept
  have depth : readLE out (vm + 296) 8 = word d := by
    simpa [BitVec.add_assoc] using h.header.2.1
  obtain ⟨⟨pc, a, mem⟩, run, ready, stack, tg, receiver, same⟩ :=
    stackLimitPush (r := rs) method.1 method.2.1 frame align engine.1.2.1 engine.2.2.1
      h.top h.nil h.calls.2.2.1 depth bound h.fields.2.2.2.2.2
  dsimp only at ready stack tg receiver same
  subst pc mem
  have view := h.input.view
  have cursor : signed32 (readLE out (vm + 204) 4) = (bytes.length : Int) := by
    simpa [BitVec.add_assoc] using view.cursor
  have nil : readLE out (vm + 248) 8 = 0 := by simpa [BitVec.add_assoc] using h.input.clear
  obtain ⟨u, path, done⟩ :=
    terminalDone method.1 method.2.1 (engine.apart method.2.2.1)
      engine.1.2.1 engine.2.1 engine.2.2.1 receiver h.opcode nil
      (cursor.trans (signedLength view size).symm) h.fields.2.2.2.1 h.fields.2.2.2.2.2
  rw [stack, tg.trans h.thread] at done
  exact ⟨u, run.trans path, done⟩

end BtcLean.Impl.ISA.RV64.Execute
