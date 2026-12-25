import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.RV64.CoreDeleteBody

/-!
  # Growing the result of FindAndDelete on RV64

  The function makes room for new bytes in two places, once in the scan and
  once for the rest of the script. Both places use the same requests with
  other registers. So the effect on the memory is proved once, and the
  registers are a parameter.

  Checked claims:
  * An inline result moves to its first block with the same bytes.
  * A result in a block moves to a larger block with the same bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)
open X86 (Counts.value)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap start : Memory} {sp cell back data cur site site2 a : Word}
  {own mine news rs : List (Word × Nat)} {k n c cap : Nat} {g : Nat → Word} {u : State}
  {post : State → Prop} {out : List UInt8} {Q : Word → State → Prop}

/-- The temporary slots are unchanged. -/
def Temps (sp : Word) (m heap : Memory) : Prop :=
  ∀ (o : Word) (n : Nat), 16 ≤ o.toNat ∧ o.toNat + n ≤ 48 →
    readLE heap (sp + o) n = readLE m (sp + o) n

/-- Storage calls keep the temporary slots. -/
theorem DeleteFrame.temps (h : DeleteFrame H S base start own news k g sp cell back cur m)
    (frame : StackFrame S 4096 224 sp) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, r = callRange sp ∨ Apart r S) : Temps sp m heap := fun o n fit =>
  have ⟨own, clear⟩ := h.slot frame gap o n (by omega)
  keep.read own clear

/-- The object after its new block has been entered. -/
def enterBlock (m : Memory) (sp a : Word) (c n : Nat) : Memory :=
  storeLE 4 (storeLE 4 (storeLE 8 m (sp + 72#64) a) (sp + 80#64) (word c)) (sp + 100#64)
    (word (n + 29))

/-- Only the object changes. -/
theorem enterBlock_changes (m : Memory) (sp a : Word) (c n : Nat) :
    Changes [(sp + 72#64, 32)] m (enterBlock m sp a c n) := by
  have own : ((sp + 72#64, 32) : Word × Nat) ∈ [(sp + 72#64, 32)] := List.mem_singleton.mpr rfl
  refine .trans (.trans (.store own (off := 0) (by decide) (by simp) _ _)
    (.store own (off := 8) (by decide) ?_ _ _)) (.store own (off := 28) (by decide) ?_ _ _) <;>
    (rw [BitVec.add_assoc]; rfl)

/-- The three fields. -/
theorem enterBlock_fields (m : Memory) (sp a : Word) {c n : Nat} (hc : c < 2 ^ 32)
    (hn : n + 29 < 2 ^ 32) :
    readLE (enterBlock m sp a c n) (sp + 72#64) 8 = a ∧
      readLE (enterBlock m sp a c n) (sp + 80#64) 4 = word c ∧
      readLE (enterBlock m sp a c n) (sp + 100#64) 4 = word (n + 29) := by
  have low := X86.Counts.low hc
  have low2 := X86.Counts.low hn
  unfold enterBlock
  refine ⟨?_, ?_, ?_⟩ <;> rv_norm [low, low2]

/-- An inline result moves to its first block. -/
theorem DeleteMemory.first (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (h : DeleteMemory H S base start mine news (k + 1) g sp cell back cur data 0 out u.mem)
    (call : Calling sp u.regs u.mem (HeapService.malloc).base site u) (even : site.toNat % 2 = 0)
    (even2 : site2.toNat % 2 = 0) (count : u.regs 10 = word c) (large : 28 < c)
    (limit : c ≤ heapLimit)
    (second : ∀ v, CallSite sp u.regs site v → v.regs 10 ≠ 0 → Temps sp u.mem v.mem →
      Linked p v.mem → ∃ t, CheckedTrace p v t ∧
        Calling sp t.regs t.mem (HeapService.copy).base site2 t ∧ t.regs 10 = v.regs 10 ∧
        t.regs 11 = sp + 72#64 ∧ t.regs 12 = word out.length ∧
        Changes (spots sp [(16, 16)]) v.mem t.mem ∧
        ∀ w, CallSite sp t.regs site2 w → Temps sp t.mem w.mem → Linked p w.mem →
          ∃ z, CheckedTrace p w z ∧ Q (v.regs 10) z ∧
            z.mem = enterBlock w.mem sp (v.regs 10) c out.length)
    (next : ∀ a z, Q a z →
      DeleteMemory H S base start mine ((a, c) :: news) k g sp cell back cur a c out z.mem →
      Served p lib post z) : Served p lib post u := by
  obtain ⟨short, rfl, field⟩ : out.length ≤ 28 ∧ data = sp + 72#64 ∧
      ShaReply.argument u.mem data (word out.length) = out := by
    refine ⟨?_, ?_, h.object.bytes⟩ <;>
      rcases h.object.form with ⟨short, eq, -⟩ | ⟨bad, -⟩ <;> first | exact eq | omega
  have value : (word out.length).toNat = out.length := Counts.value (by omega)
  have low (rs) (eq : rs = [callRange sp]) : ∀ r ∈ rs, r = callRange sp ∨ Apart r S := by
    simp [eq]
  have small : c < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  have first : DeleteFrame H S base start mine news (k + 1) g sp cell back cur u.mem := h.frame
  have object : Part (sp + 72#64, 32) S := frame.slot 72 32 (by decide)
  have head : Part (sp + 72#64, out.length) (sp + 72#64, 32) := .head (by omega)
  refine request ses frame (by decide) call even first.work first.trail (deleteScratch sp) count
    (by omega) limit fun v site grant work2 trail2 => ?_
  have frame2 := first.called frame grant.keeps (low _ rfl) work2 trail2
  obtain ⟨own1, clear1⟩ := first.slot frame (low _ rfl) 72 32 (by decide)
  have bytes2 : ShaReply.argument v.mem (sp + 72#64) (word out.length) = out :=
    (grant.keeps.argument (value.symm ▸ own1.head _ (by omega))
      (value.symm ▸ fun r mem i lt => clear1 r mem i (by omega))).trans field
  obtain ⟨t, path, call3, dst, src, many, keep3, third⟩ :=
    second v site grant.nonzero (first.temps frame grant.keeps (low _ rfl)) (ses.code work2)
  have frame3 := frame2.stores frame keep3 (by decide) (by decide)
  have bytes3 : ShaReply.argument t.mem (sp + 72#64) (word out.length) = out :=
    (keep3.argument (value.symm ▸ fun r mem i lt =>
      StackBlock.clearSpot sp 72 32 (by decide) r mem i (by omega))).trans bytes2
  have away : Apart (v.regs 10, c) S := work2.away _ List.mem_cons_self
  have part : Part (v.regs 10, out.length) (v.regs 10, c) := .head (by omega)
  have scratch : Part (callRange sp) S := frame.scratch (by decide) _ (by simp)
  refine .code path (transfer ses frame (by decide) call3 even2
    (.inr ⟨rfl, (away.mono part).mono_right (head.trans object)⟩) frame3.work frame3.trail
    (deleteScratch sp) dst src many (by omega)
    (span_head (ses.stack object).1 (by omega))
    ((apart_offsets (by decide) : Apart (callRange sp) (sp + 72#64, 32)).mono_right head)
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, part⟩
    ((away.mono part).mono_right scratch).symm
    ⟨_, List.mem_append_right _ List.mem_cons_self, part⟩
    fun w site4 keep4 same _ work4 trail4 => ?_)
  have gap4 : ∀ r ∈ [(v.regs 10, out.length), callRange sp], r = callRange sp ∨ Apart r S := by
    simp [away.mono part]
  have keeps4 : H.Keeps _ t.mem w.mem := .changes keep4 fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact frame3.work.owned ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, part⟩
    · exact frame3.work.owned ⟨S, List.mem_cons_self, scratch⟩
  have frame4 := frame3.called frame keeps4 gap4 work4 trail4
  obtain ⟨z, path5, done, mem⟩ :=
    third w site4 (frame3.temps frame keeps4 gap4) (ses.code work4)
  refine .code path5 (next _ z done (frame4.publish (by simp) frame ?_
    ((moved_argument (by omega) same).trans bytes3) (by omega) large small ?_ ?_ ?_))
  · exact mem ▸ enterBlock_changes _ _ _ _ _
  all_goals rw [mem]
  · exact (enterBlock_fields w.mem sp _ (by omega) (by omega)).1
  · exact (enterBlock_fields w.mem sp _ (by omega) (by omega)).2.1
  · exact (enterBlock_fields w.mem sp _ (by omega) (by omega)).2.2

/-- A full block is replaced by a larger one. -/
theorem DeleteMemory.larger (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (h : DeleteMemory H S base start mine news (k + 1) g sp cell back cur data cap out u.mem)
    (some : 28 < cap)
    (call : Calling sp u.regs u.mem (HeapService.realloc).base site u)
    (even : site.toNat % 2 = 0) (block : u.regs 10 = data) (count : u.regs 11 = word c)
    (large : 28 < c) (limit : c ≤ heapLimit) (le : out.length ≤ c)
    (second : ∀ v, CallSite sp u.regs site v → v.regs 10 ≠ 0 → Temps sp u.mem v.mem →
      Linked p v.mem → ∃ z, CheckedTrace p v z ∧ Q (v.regs 10) z ∧
        z.mem = storeLE 4 (storeLE 8 v.mem (sp + 72#64) (v.regs 10)) (sp + 80#64) (word c))
    (next : ∀ a z, Q a z →
      DeleteMemory H S base start mine ((a, c) :: news) k g sp cell back cur a c out z.mem →
      Served p lib post z) : Served p lib post u := by
  have small : c < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  have form : ScriptBlock u.mem (sp + 72#64) data cap out.length := by
    rcases h.object.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · omega
    · exact block
  have fits := form.fits
  have value : (word out.length).toNat = out.length := Counts.value (by omega)
  have blocks := scriptBlocks_some (data := data) some
  have first := h.frame
  have away := h.away some
  have known := h.known (data, cap) (by simp [blocks])
  rw [blocks] at first
  have gap : ∀ r ∈ [(data, cap), callRange sp], r = callRange sp ∨ Apart r S := by simp [away]
  refine resize ses frame (by decide) call even first.work first.trail (deleteScratch sp)
    ⟨(data, cap), by simp [known], .refl⟩ block count (by omega) limit
    fun v site grant work2 trail2 => ?_
  have frame2 := first.called frame grant.keeps gap work2 trail2
  obtain ⟨own1, clear1⟩ := first.slot frame gap 100 4 (by decide)
  have size : readLE v.mem (sp + 100#64) 4 = word (out.length + 29) := by
    refine (grant.keeps.read own1 clear1).trans ?_
    have := form.size
    rwa [BitVec.add_assoc] at this
  have bytes2 : ShaReply.argument v.mem (v.regs 10) (word out.length) = out :=
    (grant.argument (value.symm ▸ fits) (value.symm ▸ le)).trans h.object.bytes
  obtain ⟨z, path, done, mem⟩ :=
    second v site grant.nonzero (first.temps frame grant.keeps gap) (ses.code work2)
  have own : ((sp + 72#64, 32) : Word × Nat) ∈ [(sp + 72#64, 32)] := List.mem_singleton.mpr rfl
  refine .code path (next _ z done (frame2.publish (by simp) frame ?_ bytes2 le large small
    ?_ ?_ ?_)) <;> rw [mem]
  · exact .trans (.store own (off := 0) (by decide) (by simp) _ _)
      (.store own (off := 8) (by decide) (by rw [BitVec.add_assoc]; rfl) _ _)
  · rv_norm [size]
  · rv_norm [X86.Counts.low (n := c) (by omega)]
  · rv_norm [size]

end BtcLean.Impl.ISA.RV64.CoreSpend
