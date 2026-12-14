import BtcLean.Impl.ISA.X86.ExecutePushWrites
import BtcLean.Impl.ISA.X86.ExecuteSplitDrop

/-!
  # Data for switching between two x86-64 btcd scripts

  Checked claims:
  * The initial plain engine has version zero, no witness program
    and the expected clean-stack bit.
  * Step's saved tokenizer pointer survives the last data push.
  * The locking header remains in the original array.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

open RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)

/-- The stack, engine, next slice and caller fields needed at the switch. -/
structure SwitchFields (heap : Memory) (sp vm pair data len capacity main bp ra : Word)
    (depth : Word := 1) : Prop where
  /-- The caller frames retain their links and saved registers. -/
  saved : SavedCalls heap sp vm bp ra
  /-- The first script is selected with no conditional execution. -/
  context : PushContext heap vm 0
  /-- Step skips P2SH and witness processing. -/
  plain : Plain heap vm 0
  /-- The policy permits multiple items on the final stack. -/
  clean : CleanOff heap vm
  /-- The original stack has the expected number of entries. -/
  header : SliceAt heap (vm + 288) main depth 1003
  /-- The locking script uses version zero. -/
  version : readLE heap (vm + 80) 2 = 0
  /-- The engine still points to the constructor's two-header array. -/
  array : readLE heap (vm + 128) 8 = pair
  /-- The second slice is the supplied locking script. -/
  slice : SliceAt heap (pair + 24) data len capacity
  /-- The dispatch path preserved the tokenizer pointer saved by Step. -/
  dest : readLE heap (sp + 360) 8 = vm + 176

private theorem basic (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (nonempty : len ≠ 0) (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false) :
    Plain s.mem vm 0 ∧ CleanOff s.mem vm ∧ readLE s.mem (vm + 80) 2 = 0 := by
  have model := returnedFrame h
  have src : readLE s.mem (vm + 0) 4 = ((r 8).truncate 32).zeroExtend 64 := by
    simp (disch := decide) only [model.bytes.read, completed, txCopy, List.foldl_cons,
      List.foldl_nil, tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
    simpa using stacksModel_flags vm pair len r main alt
  rw [CleanOff, src]
  refine ⟨?_, by simpa [BitVec.zeroExtend, BitVec.truncate] using clean, ?_⟩
  all_goals
    simp (disch := decide) only [Plain, model.bytes.read, completed, txCopy,
      List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel,
      mainModel, stackStores, scriptsModel, assigned, nonempty, ↓reduceIte, fields,
      DisjointRead.read_field, Scan.read_eight]
    simp [readLE]

/-- The last dispatch leaves the saved tokenizer pointer in the Step frame. -/
theorem PushedSlice.switchReceiver
    (done : PushedSlice p t sp vm main data bytes pos cap d 1003 token ordinal count u w)
    (path : ReadOpcode p t sp vm data bytes pos cap token [] ordinal count u)
    (room : d < 1003)
    (apart : DisjointRead sp 440 vm 440) (outside : DisjointRead main (24 * 1003) sp 440) :
    readLE w.mem (sp + 360) 8 = vm + 176 := by
  obtain ⟨_, _, _, _, _, _, _, _, published, _, call, _⟩ := path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pushed⟩ := call
  have low : DisjointRead sp 152 (sp + 360) 8 := by
    simpa using (show DisjointRead (sp + 0#64) 152 (sp + 360) 8 from
      DisjointRead.atOffsets _ (by decide))
  have target := (published.frame.slots apart).2.1
  have slot := (outside.storeField (24 * d) 24 (by omega)).field 360 8 (by decide)
  rw [done.back.2.2.2.2.2.2.2.2.2.1]
  refine (pushMemory_read (d := d) (main := main) low
    ((apart.flip.storeField 296 8 (by decide)).field 360 8 (by decide)) slot _ _ _ _).trans ?_
  rw [pushed]
  exact ((low.storeField 120 8 (by decide)).read_store _ _).trans target

/-- The data needed for the script switch can be recovered after
any number of pushes from the writes of the loop and the last Step. -/
theorem SwitchFields.ofFrame {depth : Word}
    (writes : PushFrame (child old) vm main s.mem w.mem)
    (saved : SavedCalls w.mem (child old) vm (r 5) ra)
    (context : PushContext w.mem vm 0)
    (header : SliceAt w.mem (vm + 288) main depth 1003)
    (dest : readLE w.mem (child old + 360) 8 = vm + 176)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (nonempty : len ≠ 0) (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (clear : Clear old vm 440) (headers : Clear old pair 48) :
    SwitchFields w.mem (child old) vm pair (r 0) (r 3) (r 1) main (r 5) ra depth := by
  have model := returnedFrame h
  have apart := separate clear
  obtain ⟨plain, policy, version⟩ := basic h nonempty clean
  have pointer : readLE s.mem (vm + 128) 8 = pair := by simpa using h.headers.1.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := id h
  have obj := items.apart (model.engine.protectedSpan.mono fun _ ha => Or.inl ha)
  have engine (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (idx : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat)
      (tok : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat)
      (dep : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat) :
      readLE w.mem (vm + off) n = readLE s.mem (vm + off) n :=
    writes _ _ (by simpa using apart.field off.toNat n fits)
      (by simpa using obj.field off.toNat n fits) (DisjointRead.atOffsets vm idx)
      (DisjointRead.atOffsets vm tok) (DisjointRead.atOffsets vm dep)
  refine ⟨saved, context, ?_, ?_, header, ?_, ?_, ?_, dest⟩
  · simp (disch := decide) only [Plain, engine]
    exact plain
  · simp (disch := decide) only [CleanOff, engine]
    exact policy
  · exact (engine 80 2 (by decide) (by decide) (by decide) (by decide)).trans version
  · exact (engine 128 8 (by decide) (by decide) (by decide) (by decide)).trans pointer
  have remote := model.array.apart model.engine.protectedSpan
  have upper := items.apart model.array.protectedSpan
  have eq (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE w.mem (pair + off) 8 = readLE s.mem (pair + off) 8 :=
    writes _ _ (by simpa using (separate headers).field off.toNat 8 fits)
      (by simpa using upper.field off.toNat 8 fits)
      (by simpa using (remote.flip.storeField 160 8 (by decide)).field off.toNat 8 fits)
      (by simpa using (remote.flip.storeField 176 88 (by decide)).field off.toNat 8 fits)
      (by simpa using (remote.flip.storeField 296 8 (by decide)).field off.toNat 8 fits)
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, eq]
  simpa only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] using model.locking

/-- Both the linked call chain and the supplied second slice survive
the first push, even though the tokenizer and main depth have changed. -/
theorem SwitchFields.ofFirst
    (post : PushAfter p live m old vm main (r 5) ra data bytes 0 cap 0 token 0 0 t u w)
    (entry : AtStep (incoming s.mem (child old) ra) (child old) fs vm (r 5) (r 14) t)
    (path : ReadOpcode p t (child old) vm data bytes 0 cap token [] 0 0 u)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (nonempty : len ≠ 0) (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (image : ParserImage p live m old (r 14)) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440) (headers : Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440) :
    SwitchFields w.mem (child old) vm pair (r 0) (r 3) (r 1) main (r 5) ra := by
  have model := returnedFrame h
  have apart := separate clear
  have frame : Framed s.mem t.mem (child old) 440 := by
    rw [entry.2.2.2.2.2.2.2.2]
    exact beforeStep_framed _ _ _ _ _
  have context := entry.pushContext h image code free clear
  rw [ite_eq_right nonempty] at context
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := id h
  have obj := items.apart (model.engine.protectedSpan.mono fun _ ha => Or.inl ha)
  have slot := obj.storeField 0 24 (by decide)
  exact SwitchFields.ofFrame (w := w)
    ((PushFrame.start frame).trans (post.done.frame path (by decide))) post.saved
    (post.done.fields path slot apart context).1 post.done.back.2.2.2.2.2.2.2.2.2.2.1
    (post.done.switchReceiver path (by decide) apart outside) h nonempty clean clear headers

end BtcLean.Impl.ISA.X86.Execute
