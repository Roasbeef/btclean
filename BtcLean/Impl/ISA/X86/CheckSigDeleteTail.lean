import BtcLean.Impl.ISA.X86.CheckSigDeleteInput
import BtcLean.Impl.ISA.X86.CheckSigDeleteInsert
import BtcLean.Impl.ISA.X86.CheckSigDeleteTailCopy
import BtcLean.Impl.ISA.X86.CheckSigDeleteTailPieces

/-!
  # Appending the unread rest on x86-64

  After the scan has found a match, the rest of the script is appended to
  the result. The result may be inline, may move to its first block or
  may need a larger one, as for a kept token.

  Checked claims:
  * In every case the result ends with the unread rest.
  * At most one request is used.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap start : Memory} {fs sp back script data src cur : Word}
  {mine news os : List (Word × Nat)} {k cap total steps found : Nat} {g q r : Nat → Word}
  {u w : State} {post : State → Prop} {out new : List UInt8}

/-- The registers of the copy survive a call. -/
theorem TailCopy.same {t : Nat → Word} {n : Nat} (h : TailCopy r src n found)
    (same : ∀ j ∈ calleeSaved, t j = r j) : TailCopy t src n found := by
  rw [calleeSaved_all] at same
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := same
  exact ⟨r3.trans h.first, r5.trans h.count, r12.trans h.wide, r13.trans h.found, r15.trans h.last⟩

/-- The whole result is complete in the local object. -/
def Tailed (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp fs back script cur : Word)
    (found : Nat) (bytes : List UInt8) (v : State) : Prop :=
  ∃ d c news steps, CallSite sp fs v.regs (delete + 1010) v ∧ v.regs 13 = word found ∧
    v.regs 5 = word (sizeField c bytes.length) ∧ (∀ b ∈ scriptBlocks d c, b ∈ news) ∧
    DeleteMemory H S base start (scriptBlocks d c ++ mine) news (k + steps) g sp fs back script
      cur v.mem ∧ HeapScript v.mem (sp + 80#64) d c bytes

/-- The call of memmove that moves nothing, and the copy after it. -/
private theorem tailLand (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news (k + steps) g sp fs
      back script cur u.mem)
    (known : ∀ b ∈ scriptBlocks data cap, b ∈ news)
    (object : HeapScript u.mem (sp + 80#64) data cap out)
    (call : Calling sp fs r m (HeapService.move).base (delete + 968) u)
    (df : u.directionFlag = false) (zero : u.regs 2 = 0) (copy : TailCopy r src new.length found)
    (place : readLE u.mem sp 8 = data + word out.length)
    (fits : ScriptFits cap (out.length + new.length))
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Tailed H S base start mine k g sp fs back script cur found (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  refine h.slide ses frame call df (by decide) zero fun v site keep mem => ?_
  have object2 := h.object object frame keep (by decide) (by decide)
  have source := kept.source ses mem
  have place2 : readLE v.mem sp 8 = data + word out.length := by
    have := keep.read (StackBlock.clearSpot (os := [(18446744073709547512#64, 4096)]) sp 0 8
      (by decide))
    rw [show sp + 0 = sp from BitVec.add_zero sp] at this
    exact this.trans place
  have room := frame.room ses (by decide)
  have short := object.short
  have small := kept.small
  have total : sizeField cap out.length + new.length =
      sizeField cap (out.length + new.length) := by
    unfold sizeField
    split <;> omega
  have bound : sizeField cap (out.length + new.length) < 2 ^ 32 := by
    rcases fits with ⟨rfl, le⟩ | ⟨some, le⟩
    · simp only [sizeField, ↓reduceIte]
      omega
    · rcases object.form with ⟨-, -, rfl, -⟩ | ⟨-, block⟩
      · omega
      · have := block.small
        unfold sizeField
        split <;> omega
  have own := deleteObject sp
  have away (some : 28 < cap) : Apart (data, cap) S :=
    h.work.away _ (by simp [scriptBlocks_some some])
  obtain ⟨r1, own1, part⟩ := object.tail_part fits
  have inside : ∃ b ∈ S :: (scriptBlocks data cap ++ mine),
      Part (data + word out.length, new.length) b := by
    rcases List.mem_cons.mp own1 with rfl | own1
    · exact ⟨S, by simp, part.trans (own.trans frame.inside)⟩
    · exact ⟨r1, by simp [own1], part⟩
  have write : UserSpan p.writable (data + word out.length) new.length :=
    ses.writable mem.work (r := (data + word out.length, new.length)) inside (by dsimp only; omega)
  have apart : Apart (data + word out.length, new.length) (src, new.length) := by
    rcases List.mem_cons.mp own1 with rfl | own1
    · exact source.frame.mono (part.trans own)
    · rcases object.form with ⟨-, -, rfl, -⟩ | ⟨some, -⟩
      · simp [scriptBlocks] at own1
      · rw [scriptBlocks_some some, List.mem_singleton] at own1
        exact (own1 ▸ source.block some).mono part
  have gap : Apart (data + word out.length, new.length) (sp + 108#64, 4) := by
    have far := object.tail_field fits fun some => (away some).mono_right (own.trans frame.inside)
    rwa [BitVec.add_assoc] at far
  have field : readLE v.mem (sp + 108#64) 4 = word (sizeField cap out.length) := by
    have := object2.field
    rwa [BitVec.add_assoc] at this
  have linked := ses.code mem.work
  obtain ⟨pc, top, same, tls, df2⟩ := site
  have copy2 := copy.same same
  obtain ⟨pc0, r0, f, m0, fs0⟩ := v
  dsimp only at *
  subst tls pc
  obtain ⟨-, t, path, pc1, tls1, top1, found1, size1, mid, keep1, field1, copied⟩ :=
    tailRest (f := f) (fs := fs0) linked room top copy2 place2 field (by rw [total]; exact bound)
      source.read write apart.reads gap.reads
  rw [total] at size1 field1
  have sizePart : Part (sp + 108#64, 4) (sp + 80#64, 32) := .offsets (by decide)
  have whole : Changes [(sp + 80#64 + 28#64, 4), (data + word out.length, new.length)] m0
      t.mem := by
    rw [BitVec.add_assoc]
    exact (keep1.mono (by simp)).trans (copied.changes.mono (by simp))
  have size : readLE t.mem (sp + 80#64 + 28#64) 4 =
      word (sizeField cap (out.length + new.length)) := by
    rw [BitVec.add_assoc]
    exact (copied.changes.read (.single gap.reads)).trans field1
  have value : (word new.length).toNat = new.length := Counts.value (by omega)
  have tail : ShaReply.argument t.mem (data + word out.length) (word new.length) = new := by
    refine (copied.argument (by omega)).trans (Eq.trans (keep1.argument (.single ?_)) source.bytes)
    rw [value]
    exact (source.frame.mono (sizePart.trans own)).reads
  have result := object2.append fits
    (fun some => (away some).mono_right (own.trans frame.inside)) whole size tail
  have mem1 := mem.touch frame whole fun r2 own2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at own2
    rcases own2 with rfl | rfl
    · exact .inr (.inl (by rw [BitVec.add_assoc]; exact sizePart))
    · rcases List.mem_cons.mp own1 with rfl | own1
      · exact .inr (.inl part)
      · exact .inr (.inr ⟨r1, by simp [own1], known r1 own1, part⟩)
  refine .code path (next t ⟨data, cap, news, steps, ⟨pc1, top1, fun _ _ => rfl, tls1,
    path.direction.trans df2⟩, found1, ?_, known, mem1, result⟩)
  rwa [List.length_append]

/-- The result has room. -/
private theorem tailRoom (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news (k + steps) g sp fs
      back script cur u.mem)
    (known : ∀ b ∈ scriptBlocks data cap, b ∈ news)
    (object : HeapScript u.mem (sp + 80#64) data cap out)
    (path : CheckedTrace p u w) (df : u.directionFlag = false)
    (call : Calling sp fs w.regs m (HeapService.move).base (delete + 968) w)
    (keep : Changes (spots sp [(0, 8)]) u.mem m) (zero : w.regs 2 = 0)
    (copy : TailCopy w.regs src new.length found)
    (place : readLE m sp 8 = data + word out.length)
    (fits : ScriptFits cap (out.length + new.length))
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Tailed H S base start mine k g sp fs back script cur found (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  have link := call.changes (os := [(0, 8), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  refine .code path (tailLand ses frame (h.stores frame link (by decide) (by decide) (by decide)
    (by decide)) known (h.object object frame link (by decide) (by decide)) call
    (path.direction.trans df) zero copy ?_ fits kept next)
  rw [call.mem, linkSlot_eq, StackReads.topSkips _ (by decide)]
  exact place

/-- The inline result moves to its first block. -/
private theorem tailFirst {rest : Nat} (ses : Session p H lib S base fs)
    (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start mine news (k + (rest + 1)) g sp fs back script cur u.mem)
    (result : DeleteResult u.mem sp (sp + 80#64) 0 out)
    (path : CheckedTrace p u w)
    (df : u.directionFlag = false)
    (call : Calling sp fs w.regs m (HeapService.malloc).base (delete + 1467) w)
    (copy : TailCopy w.regs src new.length found)
    (big : 28 < out.length + new.length) (limit : slack (out.length + new.length) ≤ heapLimit)
    (count : w.regs 7 = word (slack (out.length + new.length)))
    (want : w.regs 14 = word (slack (out.length + new.length))) (same : m = u.mem)
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Tailed H S base start mine k g sp fs back script cur found (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  subst same
  obtain ⟨short, field⟩ : out.length ≤ 28 ∧ readLE u.mem (sp + 8#64) 4 = word out.length := by
    refine ⟨?_, result.spill⟩
    rcases result.script.form with ⟨short, -⟩ | ⟨bad, -⟩ <;> omega
  have large : 28 < slack (out.length + new.length) := by unfold slack; omega
  have wide : slack (out.length + new.length) < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  have link := call.changes (os := [(18446744073709551608#64, 8)])
    .refl (by decide)
  have memw := h.stores frame link (by decide) (by decide) (by decide) (by decide)
  have bytesw : ShaReply.argument w.mem (sp + 80#64) (word out.length) = out := by
    refine (link.argument ?_).trans result.script.bytes
    rw [Counts.value (by omega)]
    exact fun r mem i lt => StackBlock.clearSpot sp 80 32 (by decide) r mem i (by omega)
  refine .code path (memw.request ses frame call (path.direction.trans df) (by decide) count
    (by omega) limit fun v site grant mem2 => ?_)
  -- the block is new, and the frame is unchanged
  have low : ∀ r ∈ [callRange sp], r = callRange sp ∨ Apart r S := by simp
  obtain ⟨-, -, field1⟩ := memw.slot frame grant.keeps low 8 4 (by decide) (by decide)
  obtain ⟨own1, clear1, -⟩ := memw.slot frame grant.keeps low 80 32 (by decide) (by decide)
  have value : (word out.length).toNat = out.length := Counts.value (by omega)
  have bytes1 : ShaReply.argument v.mem (sp + 80#64) (word out.length) = out := by
    refine (grant.keeps.argument ?_ ?_).trans bytesw
    · rw [value]
      exact own1.head _ (by omega)
    · rw [value]
      exact fun r mem i lt => clear1 r mem i (by omega)
  have field2 := field1.trans ((link.read (StackBlock.clearSpot sp 8 4 (by decide))).trans field)
  have away := mem2.work.away _ List.mem_cons_self
  have use := (mem2.work.usable _ List.mem_cons_self).1
  have room := frame.room ses (by decide)
  have linked := ses.code mem2.work
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨pc2, top2, same2, tls2, df2⟩ := site
  dsimp only at *
  subst pc2 tls2
  have writable : UserSpan p.writable (r2 0) (slack (out.length + new.length)) :=
    ⟨use.1, fun i lt => ⟨(use.2 i lt).1, (use.2 i lt).2.2⟩⟩
  have le : out.length ≤ slack (out.length + new.length) := by unfold slack; omega
  have want2 : r2 14 = word (slack (out.length + new.length)) :=
    (same2 14 (by simp [calleeSaved])).trans want
  obtain ⟨-, t3, path3, pc3, tls3, same3, r31, r30, copied⟩ :=
    tailPieces (f := f2) (fs := fs2) linked room top2 rfl field2 short grant.nonzero
      (writable.head _ le) ((away.mono_right (frame.slot 80 32 (by decide))).heads le (by omega))
      ((away.mono_right (frame.slot 8 4 (by decide))).heads le le_rfl)
  have linked3 := linked.trace path3
  have field3 : readLE t3.mem (sp + 8#64) 4 = word out.length :=
    (copied.changes.read (.single ((away.mono_right (frame.slot 8 4 (by decide))).heads le
      le_rfl))).trans field2
  have copy3 : TailCopy t3.regs src new.length found :=
    (copy.same same2).same fun j mem => same3 j (List.mem_cons_of_mem _ mem)
  obtain ⟨pc3', r3, f3, m3, fs3⟩ := t3
  dsimp only at *
  subst pc3 tls3
  obtain ⟨-, t4, path4, heap, copy4, call4, zero, place, ptr, cap4, size, keep4⟩ :=
    tailFilled (f := f3) (fs := fs3) linked3 room ((same3 4 (by simp)).trans top2) copy3 r31 r30
      ((same3 14 (by simp [calleeSaved])).trans want2) field3 short wide
  have link4 := call4.changes (os := [(0, 8), (80, 12), (108, 4), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep4 (by decide)) (by decide)
  have skip4 (o : Word) (n : Nat) (off : ∀ i : Fin n, 8 ≤ (o + BitVec.ofNat 64 i.val -
      18446744073709551608#64).toNat) : readLE t4.mem (sp + o) n = readLE heap (sp + o) n := by
    rw [call4.mem, linkSlot_eq, StackReads.skip _ _ off]
  obtain ⟨mem4, object4⟩ := mem2.moved (by simp) frame copied link4 (by decide) (by decide)
    (by decide) (by decide) bytes1 le large wide ((skip4 80 8 (by decide)).trans ptr)
    ((skip4 88 4 (by decide)).trans cap4) ((skip4 108 4 (by decide)).trans size)
  have blocks := scriptBlocks_some (data := r2 0) large
  have path : CheckedTrace p _ t4 := path3.trans path4
  refine .code path (tailLand (data := r2 0) (cap := slack (out.length + new.length))
    (steps := rest) ses frame (by rw [blocks]; exact mem4) (by simp [blocks]) object4
    call4 (path.direction.trans df2) zero copy4 ?_
    (.inr ⟨large, by unfold slack; omega⟩) kept next)
  rw [call4.mem, linkSlot_eq, StackReads.topSkips _ (by decide)]
  exact place

/-- A full block is replaced by a larger one. -/
private theorem tailNext {rest : Nat} (ses : Session p H lib S base fs)
    (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start ((data, cap) :: mine) news (k + (rest + 1)) g sp fs back
      script cur u.mem)
    (known : (data, cap) ∈ news) (result : DeleteResult u.mem sp data cap out) (some : 28 < cap)
    (path : CheckedTrace p u w)
    (df : u.directionFlag = false)
    (call : Calling sp fs w.regs m (HeapService.realloc).base (delete + 1241) w)
    (keep : Changes (spots sp [(0, 4), (8, 8)]) u.mem m)
    (copy : TailCopy w.regs src new.length found)
    (big : cap < out.length + new.length) (limit : slack (out.length + new.length) ≤ heapLimit)
    (block : w.regs 7 = data) (count : w.regs 6 = word (slack (out.length + new.length)))
    (want : readLE m sp 4 = word (slack (out.length + new.length)))
    (old : readLE m (sp + 8#64) 8 = word out.length)
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Tailed H S base start mine k g sp fs back script cur found (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  have form : ScriptBlock u.mem (sp + 80#64) data cap out.length := by
    rcases result.script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · omega
    · exact block
  have large : 28 < slack (out.length + new.length) := by unfold slack; omega
  have wide : slack (out.length + new.length) < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  have le : out.length ≤ slack (out.length + new.length) := by unfold slack; omega
  have link := call.changes (os := [(0, 4), (8, 8), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  have memw := h.stores frame link (by decide) (by decide) (by decide) (by decide)
  have value : (word out.length).toNat = out.length :=
    Counts.value (by have := form.fits; have := form.small; omega)
  have object : HeapScript w.mem (sp + 80#64) data cap out := by
    have h2 : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news (k + (rest + 1)) g
        sp fs back script cur u.mem := by
      rw [scriptBlocks_some some]
      exact h
    exact h2.object result.script frame link (by decide) (by decide)
  refine .code path (memw.resize ses frame call (path.direction.trans df) (by decide) known block
    count (by omega) limit fun v site grant mem2 => ?_)
  have low : ∀ r ∈ [(data, cap), callRange sp], r = callRange sp ∨ Apart r S := by
    simp [memw.work.away _ List.mem_cons_self]
  obtain ⟨-, -, want1⟩ := memw.slot frame grant.keeps low 0 4 (by decide) (by decide)
  obtain ⟨-, -, old1⟩ := memw.slot frame grant.keeps low 8 8 (by decide) (by decide)
  obtain ⟨-, -, size1⟩ := memw.slot frame grant.keeps low 108 4 (by decide) (by decide)
  have skipw (o : Word) (n : Nat) (off : ∀ i : Fin n, 8 ≤ (o + BitVec.ofNat 64 i.val -
      18446744073709551608#64).toNat) : readLE w.mem (sp + o) n = readLE m (sp + o) n := by
    rw [call.mem, linkSlot_eq, StackReads.skip _ _ off]
  rw [show sp + (0 : Word) = sp from BitVec.add_zero sp] at want1
  have wantw : readLE w.mem sp 4 = readLE m sp 4 := by
    rw [call.mem, linkSlot_eq, StackReads.topSkips _ (by decide)]
  have want2 := want1.trans (wantw.trans want)
  have old2 := old1.trans ((skipw 8 8 (by decide)).trans old)
  have size2 : readLE v.mem (sp + 108#64) 4 = word (out.length + 29) := by
    refine size1.trans ((link.read (StackBlock.clearSpot sp 108 4 (by decide))).trans ?_)
    have := form.size
    rwa [BitVec.add_assoc] at this
  have bytes2 : ShaReply.argument v.mem (v.regs 0) (word out.length) = out :=
    (grant.argument (value.symm ▸ form.fits) (value.symm ▸ le)).trans object.bytes
  have room := frame.room ses (by decide)
  have linked := ses.code mem2.work
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨pc2, top2, same2, tls2, df2⟩ := site
  dsimp only at *
  subst pc2 tls2
  obtain ⟨-, t4, path4, heap, copy4, call4, zero, place, ptr, cap4, keep4⟩ :=
    tailExtended (f := f2) (fs := fs2) linked room top2 (copy.same same2) rfl grant.nonzero
      want2 old2 wide
  have link4 := call4.changes (os := [(0, 8), (80, 12), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep4 (by decide)) (by decide)
  have skip4 (o : Word) (n : Nat) (off : ∀ i : Fin n, 8 ≤ (o + BitVec.ofNat 64 i.val -
      18446744073709551608#64).toNat) : readLE t4.mem (sp + o) n = readLE heap (sp + o) n := by
    rw [call4.mem, linkSlot_eq, StackReads.skip _ _ off]
  obtain ⟨mem4, object4⟩ := mem2.published frame link4 (by decide) (by decide)
    (by decide) (by decide) bytes2 le large wide ((skip4 80 8 (by decide)).trans ptr)
    ((skip4 88 4 (by decide)).trans cap4)
    ((link4.read (StackBlock.clearSpot sp 108 4 (by decide))).trans size2)
  have blocks := scriptBlocks_some (data := r2 0) large
  refine .code path4 (tailLand (data := r2 0) (cap := slack (out.length + new.length))
    (steps := rest) ses frame (by rw [blocks]; exact mem4) (by simp [blocks]) object4
    call4 (path4.direction.trans df2) zero copy4 ?_
    (.inr ⟨large, by unfold slack; omega⟩) kept next)
  rw [call4.mem, linkSlot_eq, StackReads.topSkips _ (by decide)]
  exact place

/-- The unread rest is appended to the result. -/
theorem deleteTail (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news (k + steps) g sp fs back
      script cur u.mem)
    (known : ∀ b ∈ scriptBlocks data cap, b ∈ news) (result : DeleteResult u.mem sp data cap out)
    (left : GrowthLeft total cap steps) (fit : out.length + new.length ≤ total)
    (limit : slack total ≤ heapLimit) (site : CallSite sp fs u.regs (delete + 895) u)
    (copy : TailCopy u.regs src new.length found) (some : 0 < found) (few : found < 2 ^ 32)
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Tailed H S base start mine k g sp fs back script cur found (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  have room := frame.room ses (by decide)
  have linked := ses.code h.work
  have lim : heapLimit = 49152 := rfl
  have all : slack (out.length + new.length) ≤ heapLimit := by
    unfold slack at limit ⊢
    omega
  have most : total ≤ 32768 := by unfold slack at limit; omega
  have h0 := h
  have r0 := result
  obtain ⟨pc, top, -, tls, df⟩ := site
  obtain ⟨pc0, r, f, m0, fs0⟩ := u
  dsimp only at *
  subst tls pc
  rcases result.script.form with ⟨short, rfl, rfl, -⟩ | ⟨large, block⟩
  · have spill0 : readLE m0 (sp + 8#64) 4 = word out.length := result.spill
    obtain ⟨-, w, path, heap, copy, ⟨fits, call, zero, place, keep⟩ |
        ⟨big, call, count, want, same⟩⟩ :=
      tailInline (f := f) (fs := fs0) linked room top copy some few spill0 short (by omega)
    · exact tailRoom ses frame h0 known result.script path df call keep zero copy place
        (.inl ⟨rfl, fits⟩) kept next
    · obtain ⟨rest, rfl⟩ := left.some (by omega)
      exact tailFirst ses frame h0 r0 path df call copy big all count want same kept next
  · have field : readLE m0 (sp + 8#64) 4 = word (out.length + 29) := by
      rw [result.spill, sizeField, ite_eq_right (by omega)]
    have cap88 := block.room
    rw [BitVec.add_assoc] at cap88
    have small := block.small
    have fits := block.fits
    obtain ⟨-, w, path, heap, copy, ⟨fits, call, zero, place, keep⟩ |
        ⟨big, call, arg, count, want, old, keep⟩⟩ :=
      tailExternal (f := f) (fs := fs0) linked room top copy some few field block.ptr cap88 small
        large (by omega) (by omega)
    · exact tailRoom ses frame h0 known result.script path df call keep zero copy place
        (.inr ⟨large, fits⟩) kept next
    · obtain ⟨rest, rfl⟩ := left.some (by omega)
      rw [scriptBlocks_some large] at h0 known
      exact tailNext ses frame h0 (known _ (by simp)) r0 large path df call keep copy big
        all arg count want old kept next

end BtcLean.Impl.ISA.X86.CheckSig
