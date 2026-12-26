import BtcLean.Impl.ISA.GoFrameRaise
import BtcLean.Impl.ISA.RV64.ExecuteProgramPushes
import BtcLean.Impl.ISA.RV64.ScriptHashPayload
import BtcLean.Impl.ISA.RV64.SmallNumberStep

/-!
  # The two pushes of a Taproot locking script on RV64

  Checked claims:
  * From the first call of Step, every run pushes the version and the key. The
    premises of the loop hold afterwards.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (oneStep payload pushAdvance)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {old g vm pair main ra data cap index : Word} {key : List UInt8} {step : State}
  {post : State → Prop} {depth : Nat}

/-- The two pushes are done. -/
structure KeyPushed (p : Permissions) (H : GoHeap) (I : Word → Prop) (m before : Memory)
    (old g vm pair main ra data cap index : Word) (key : List UInt8) (depth cost : Nat)
    (u : State) : Prop where
  /-- Step checks the stack limit next. -/
  after : PushAfter (Wide H I old) u.mem old vm main ra g data index (0x51 :: 0x20 :: key)
    (0x51 :: 0x20 :: key).length cap.toNat 2 1 0 u
  /-- The premises of the loop. -/
  world : World p H I u.mem old g vm pair main depth
  /-- The inputs are unchanged. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m u.mem
  /-- The heap that was spent. -/
  grown : H.Grown cost m u.mem
  /-- The other fields of the engine are unchanged. -/
  engine : EngineKept vm before u.mem
  /-- Step has saved its pointer to the tokenizer. -/
  saved : readLE u.mem (base old + 248) 8 = vm + 176
  /-- The key is on top of the stack. -/
  item : ∃ (buf : Word) (room : Nat),
    NewEngine.SliceAt u.mem (StackPush.slot main 1) buf (word key.length) (word room) ∧
    Span I buf key.length ∧ Span p.readable buf key.length ∧ Stored buf key u.mem

/-- From the first call of Step the locking script pushes the version and the
key. -/
theorem keyPushes (w : World p H I m old g vm pair main depth)
    (code : PushCode ⟨p, H, g, I, m, vm, main, 1003⟩ lib)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (script : ParseInput p I m old g data cap (0x51 :: 0x20 :: key))
    (ready : PushReady (Wide H I old) m old vm main ra g data index (0x51 :: 0x20 :: key) 0
      cap.toNat 0 0 0 step)
    (valid : ScriptIndex index) (size : key.length = 32) (room : H.charge 9 ≤ H.room m)
    (next : ∀ u, KeyPushed p H I m step.mem old g vm pair main ra data cap index key depth
      (H.charge 9) u → Served p lib post u) :
    Served p lib post step := by
  have short : (0x51 :: 0x20 :: key).length = 34 := by simp [size]
  have parsed : Script.Token.read 0x20 key = some (⟨0x20, key⟩, []) :=
    programToken size (by decide)
  have whole : Spend.Parses (0x20 :: key) :=
    (Spend.parses_cons _ _).mpr ⟨_, _, parsed, Spend.parses_nil⟩
  refine oneStep w code aligned apart script ready valid (by omega) (by omega) rfl room
    fun t1 one => ?_
  have script1 := script.rebase (J := I) one.frame.same fun _ => id
  refine Served.block (one.world.next one.after script1 (by omega) (by omega) (by decide)) ?_
  rintro t2 ⟨mem2, ready2⟩
  refine Served.block (pushAdvance one.world script1 ready2 valid (by decide) (by omega) (by omega)
    whole parsed (show 1 ≤ 32 by decide) (show 32 ≤ 78 by decide) (by dsimp only; omega)) ?_
  rintro t3 ⟨two, item⟩
  obtain ⟨buf, icap, slot, mine, readable, view, -, -⟩ := payload item script1 (by omega) parsed
  have tail : 0 + 1 + (⟨0x20, key⟩ : Script.Token).byteSize = (0x51 :: 0x20 :: key).length := by
    have h := (Script.Token.read_consumes parsed).2.2.2
    simp only [List.length_cons, List.length_nil] at h ⊢
    omega
  have after := two.after
  rw [tail] at after
  refine next t3 ⟨after, two.world, one.frame.trans two.frame,
    by simpa using one.grown.trans two.grown, ?_, two.saved, buf, icap, slot, mine, readable, fun i
      hi =>
      (two.frame.same _ (mine.2 i hi)).trans (view i hi)⟩
  refine (one.engine.trans fun off k fits a b c => ?_).trans two.engine
  rw [mem2]
  exact (field_apart (at_ := 160) (size := 8) fits (by omega) (by decide)).read_store _ _

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
