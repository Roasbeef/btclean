import BtcLean.Impl.ISA.X86.ExecuteOverRequest
import BtcLean.Impl.ISA.X86.ExecuteOverBox

/-!
  # The x86-64 caller state after the operation limit check

  The checked runtime transition copies the local error. The opcode
  frame ends below its saved base pointer, and the count store is
  separate from the engine index, cursor and main stack.

  Checked claims:
  * Both opcode slots and the earlier caller links survive.
  * The count is 202, the cursor is 203 and the index is 202.
  * The main stack still has depth one.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart readByte)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t start : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}

/-- The method saves its links in the opcode frame and updates
the engine count before constructing the error. -/
def overCounted (heap : Memory) (sp vm : Word) : Memory :=
  storeLE 8 (nopInspect heap sp) (vm + 376) 202

/-- The opcode return restores the saved Step base pointer and
uses the link following the call to executeOpcode. -/
theorem overCounted_links (gap : DisjointRead sp 440 vm 440) (heap : Memory) :
    readLE (overCounted heap sp vm) (sp + 112) 8 = sp + 368 ∧
    readLE (overCounted heap sp vm) (sp + 120) 8 = btcdAMD64EngineStepBase + 331 := by
  have apart := gap.flip.storeField 376 8 (by decide)
  unfold overCounted
  constructor
  · erw [(apart.field 112 8 (by decide)).read_store]
    simp (disch := decide) only [nopInspect, opcodeStores, DisjointRead.read_field]
    exact Scan.read_eight ..
  erw [(apart.field 120 8 (by decide)).read_store]
  simp (disch := decide) only [nopInspect, opcodeStores, DisjointRead.read_field]
  exact Scan.read_eight ..

/-- The final OP_NOP is consumed and counted before Step can
advance the opcode index or pop the stack. -/
def OverFields (m : Memory) (vm : Word) : Prop :=
  readLE m (vm + 376) 8 = 202 ∧ readLE m (vm + 160) 8 = 202 ∧
  signed32 (readLE m (vm + 204) 4) = 203 ∧ readLE m (vm + 296) 8 = 1

/-- The error copy and return preserve the external reads, stack
links, singleton item and engine fields needed by the caller. -/
theorem NopTokenFor.overFields {buf len capacity : Word}
    (req : NopTokenFor buf len capacity live m old fs vm main bp ra g script pk 201 t)
    (regions : DropLive live protect old vm main) (free : StackClear live old)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (obj : DisjointRead main 24 vm 440)
    (engine : ∀ a n, Span live a n → DisjointRead vm 440 a n)
    (keep : Preserved protect (child old) 112 (overCounted t.mem (child old) vm) out) :
    StepData live m old vm main bp ra buf len capacity 1 out ∧ OverFields out vm := by
  obtain ⟨⟨_, token⟩, data, idx, _⟩ := req
  have same (a : Word) (n : Nat) (alive : Span protect a n)
      (gap : DisjointRead (child old) 152 a n) (count : DisjointRead (vm + 376) 8 a n) :
      readLE out a n = readLE t.mem a n :=
    (keep _ _ alive (fun i hi => le_trans (by decide : 112 ≤ 152) (gap i hi))).trans
      ((count.read_store _ _).trans (nopInspect_framed _ _ _ _ gap))
  have after := data.throughNopItem regions free clear item obj engine
    (fun a n alive gap _ count => same a n alive gap count)
  have apart := separate clear
  have field (off : Nat) (n : Nat) (fits : off + n ≤ 440) :
      DisjointRead (child old) 152 (vm + BitVec.ofNat 64 off) n :=
    fun i hi => le_trans (by decide) (apart.field off n fits i hi)
  have count := keep _ _ (regions.engine.field 376 8 (by decide))
    (fun i hi => le_trans (by decide : 112 ≤ 152) (field 376 8 (by decide) i hi))
  have index := same _ _ (regions.engine.field 160 8 (by decide)) (field 160 8 (by decide))
    (DisjointRead.atOffsets _ (by decide))
  have cursor := same _ _ (regions.engine.field 204 4 (by decide)) (field 204 4 (by decide))
    (DisjointRead.atOffsets _ (by decide))
  have done := token.2.2.2.2.2.2.2.2.2.2.1.cursor
  rw [BitVec.add_assoc] at done
  have depth := after.2.2.1.2.1
  rw [BitVec.add_assoc] at depth
  exact ⟨after, count.trans (Scan.read_eight ..), index.trans idx,
    (congrArg signed32 cursor).trans done, depth⟩

end BtcLean.Impl.ISA.X86.Execute
