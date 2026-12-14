import BtcLean.Impl.ISA.RV64.ExecuteSwitch
import BtcLean.Impl.ISA.RV64.ExecutePushRun

/-!
  # Two stack slots after a script switch

  The two headers can refer to different scripts or share the same
  payload. Each carries the capacity of its own source.

  Checked claims:
  * The two original headers and the payloads survive to the depth check.
  * The engine uses the marker and CLEANSTACK bit from the constructor.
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

/-- The linked stack and caller state with one item in each of two slots. -/
structure SplitStack (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra script sigCap data cap index : Word) (token next : Script.Token)
    (heap : Memory) : Prop where
  /-- The original Step and Execute callers are still suspended. -/
  calls : SavedCalls heap (base old) vm ra
  /-- The script pair has no P2SH or witness marker. -/
  plain : Plain heap vm index
  /-- The final check permits multiple items. -/
  clean : readLE heap (vm + 0) 4 &&& 32 = 0
  /-- The main stack contains exactly two items. -/
  header : SliceAt heap (vm + 288) main 2 1003
  /-- The earlier slice retains its exact unlocking payload. -/
  first : PushItem p live m old main script 0 0 sigCap.toNat token heap
  /-- The new top retains its source payload. -/
  second : PushItem p live m old main data 1 0 cap.toNat next heap
  /-- All original live inputs outside the constructor remain unchanged. -/
  kept : Preserved live old 296 m heap

private theorem controlFields (m : Memory) (vm pair script len cap : Word)
    (r : Nat → Word) (main alt : Word) :
    let model := completed m vm pair script len cap r main alt
    readLE model (vm + 0) 4 = ((r 15).truncate 32).zeroExtend 64 ∧
    readLE model (vm + 82) 1 = 0 := by
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
  exact ⟨by simpa using stacksModel_flags vm pair len r main alt,
    stacksModel_unmarked vm pair len r main alt⟩

/-- Two occupied slots at the locking depth check retain their own
sources, even when the second header copies the unlocking slice. -/
theorem PushAfter.splitStackAt {count : Nat}
    (state : PushAfter live m old vm main ra (r 27) (r 10) 1 pk pk.length (r 12).toNat 2 0 count t)
    (first : PushItem p live m old main script 0 0 sigCap.toNat token t.mem)
    (second : PushItem p live m old main data 1 0 cap.toNat next t.mem)
    (control : PushControl vm s.mem t.mem)
    (h : Success p live old vm pair m r script len sigCap main alt s)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0) :
    SplitStack p live m old vm main ra script sigCap data cap 1 token next t.mem := by
  have model := (returnedFrame h).bytes
  obtain ⟨flags, mark⟩ := controlFields m vm pair script len sigCap r main alt
  refine ⟨state.calls, ⟨state.fields.1, state.fields.2.1, ?_, ?_, state.fields.2.2.1⟩,
    ?_, state.header, first, second, state.kept⟩
  · exact control.2.1.trans ((model.read 82 1 (by decide)).trans mark)
  · exact control.2.2.trans ((model.read 392 8 (by decide)).trans (completed_noWitness ..))
  rw [control.1, model.read 0 4 (by decide), flags, clean]

/-- At the second depth check, the earlier slot and the new slice
give the two exact headers and payloads from their separate scripts. -/
theorem PushAfter.splitStack
    (state : PushAfter live m old vm main ra (r 27) (r 10) 1 pk pk.length (r 12).toNat 2 0 0 t)
    (first : PushItem p live m old main script 0 0 sigCap.toNat token step.mem)
    (second : PushItem p live m old main (r 10) 1 0 (r 12).toNat next t.mem)
    (prior : PriorSlots main 1 step.mem t.mem)
    (control : PushControl vm s.mem t.mem)
    (h : Success p live old vm pair m r script len sigCap main alt s)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0) :
    SplitStack p live m old vm main ra script sigCap (r 10) (r 12) 1 token next t.mem :=
  state.splitStackAt (first.keep prior (by decide) state.kept) second control h clean

end BtcLean.Impl.ISA.RV64.Execute
