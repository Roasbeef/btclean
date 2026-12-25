import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.RV64.ExecuteDataEffects
import BtcLean.Impl.ISA.RV64.ExecuteSequence

/-!
  # The locking script of a version 0 witness program on RV64

  The script pushes an empty item and then the program. The opcode loop runs
  it like any other script before it looks at the witness.

  Checked claims:
  * An empty push keeps the engine fields that a data push keeps.
  * From the first opcode, every run gets to the end of the script with the two
    items on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {old g vm pair main ra data : Word}
  {index capacity : Word} {bytes program rest : List UInt8} {t : State}
  {d pos ordinal count : Nat} {token : Script.Token}

/-- OP_0 pushes an empty item, stated with the premises of the loop only. -/
theorem PushReady.nilKept
    (ready : PushReady live m old vm main ra g data index bytes pos capacity.toNat d ordinal count
      t)
    (valid : ScriptIndex index) (env : LoopEnv p live m old g vm pair main)
    (ctx : ParseInput p live m old g data capacity bytes)
    (space : d < 1003) (size : bytes.length ≤ 10000) (inside : pos < bytes.length)
    (whole : Spend.Parses (bytes.drop pos))
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (⟨0, []⟩, rest)) :
    rest = bytes.drop (pos + 1) ∧ Spend.Parses rest ∧
    CheckedArrives p t (fun w =>
      PushAfter live m old vm main ra g data index bytes (pos + 1) capacity.toNat
        (d + 1) ordinal count w ∧
      PushItem p live m old main data d pos capacity.toNat ⟨0, []⟩ w.mem ∧
      EngineKept vm t.mem w.mem ∧ readLE w.mem (base old + 248) 8 = vm + 176) := by
  obtain ⟨tail, parses, w, path, after, item, -, -, out, effects, pushed⟩ :=
    ready.pushDataEffects (r := fun _ => g) valid env.held env.setup env.images env.parser ctx
      env.code env.dispatch env.table env.clear env.free env.frame env.array space size inside
      whole parsed (.inr rfl) (by decide)
  have stack := pushStackOfReturn (r := fun _ => g) env.held env.setup ctx env.free env.clear
    env.frame env.array
  obtain ⟨kept, slot⟩ := pushed.engineKept effects (initial := t.mem) (fun _ _ _ _ => rfl)
    (stack.atDepth (i := d) (by omega)) env.clear env.array
  exact ⟨tail, parses, w, path, after, item, kept, slot⟩

/-- The push of a program of at most 40 bytes is one token. -/
theorem programToken {op : UInt8} (size : program.length = op.toNat)
    (range : 2 ≤ op.toNat ∧ op.toNat ≤ 40) :
    Script.Token.read op program = some (⟨op, program⟩, []) := by
  rw [Tokenizer.read_direct (by omega), ite_eq_left (by omega)]
  simp [← size]

/-- The locking script of a version 0 witness program leaves the empty item and
the program on the stack. -/
theorem PushReady.programPushes {op : UInt8}
    (ready : PushReady live m old vm main ra g data index (0 :: op :: program) 0 capacity.toNat
      0 0 0 t)
    (valid : ScriptIndex index) (env : LoopEnv p live m old g vm pair main)
    (ctx : ParseInput p live m old g data capacity (0 :: op :: program))
    (size : program.length = op.toNat) (range : 2 ≤ op.toNat ∧ op.toNat ≤ 40) :
    CheckedArrives p t (fun w =>
      PushAfter live m old vm main ra g data index (0 :: op :: program) (2 + program.length)
        capacity.toNat
        2 1 0 w ∧
      PushItem p live m old main data 1 1 capacity.toNat ⟨op, program⟩ w.mem ∧
      EngineKept vm t.mem w.mem ∧ readLE w.mem (base old + 248) 8 = vm + 176) := by
  have second : Script.Token.read op program = some (⟨op, program⟩, []) :=
    programToken size range
  have first : Script.Token.read 0 (op :: program) = some (⟨0, []⟩, op :: program) := by
    simp [Script.Token.read, Script.Token.directPushLength, Script.Token.lengthFieldSize,
      Serialize.decodeBitVecLE]
  obtain ⟨-, parses, w, path, after, item, kept, slot⟩ :=
    ready.nilKept valid env ctx (by decide) (by simp [size]; omega) (by simp)
      (by simpa using ctx.valid)
      (by simpa using first)
  obtain ⟨_, _, back, _, last, _, _, _, _, _, _, stored, step, go, mem, again⟩ :=
    after.nextStep ctx env.setup env.images env.parser env.held.engine env.clear
      (by simp [size]; omega)
      (by simp) (by decide)
  have same := mem.trans stored
  obtain ⟨-, -, v, push, post, top, -, -, more, saved⟩ :=
    again.pushKept valid env ctx (by decide) (by simp [size]; omega) (by simp)
      (by simpa using parses)
      (by simpa using second) (show 1 ≤ op.toNat by omega)
      (show op.toNat ≤ 78 by omega) (by simp [size]; omega)
  have ordinal : EngineKept vm w.mem step.mem := fun off k fits token_ _ _ => by
    rw [same]
    exact (field_apart (at_ := 160) (size := 8) fits (by omega) (by decide)).read_store _ _
  refine ⟨v, ((path.trans (back.tail last)).trans go).trans push, ?_, top,
    (kept.trans ordinal).trans more, saved⟩
  have span : 0 + 1 + (⟨op, program⟩ : Script.Token).byteSize = 2 + program.length := by
    have h := (Script.Token.read_consumes second).2.2.2
    simp only [List.length_cons, List.length_nil] at h
    omega
  rwa [span] at post

end BtcLean.Impl.ISA.RV64.Execute
