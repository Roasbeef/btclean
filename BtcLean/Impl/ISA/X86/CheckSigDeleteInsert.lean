import BtcLean.Impl.ISA.X86.CheckSigDeleteBlock
import BtcLean.Impl.ISA.X86.CheckSigDeleteExtend
import BtcLean.Impl.ISA.X86.CheckSigDeletePieces

/-!
  # Appending one kept token on x86-64

  The scan copies the bytes between two iterators to the end of the new
  script. The new script may be inline, may move to its first block or
  may need a larger one.

  Checked claims:
  * In every case the new script ends with the kept bytes.
  * At most one request is used.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap start : Memory} {fs sp back script data src cur : Word}
  {mine news os : List (Word × Nat)} {k cap total steps : Nat} {g q r : Nat → Word} {u w : State}
  {post : State → Prop} {out new : List UInt8}

/-- The new script survives stores to the working slots. -/
theorem DeleteMemory.object
    (h : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news k g sp fs back script
      cur m)
    (object : HeapScript m (sp + 80#64) data cap out) (frame : StackFrame S 4112 192 sp)
    (keep : Changes (spots sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 4112).toNat + o.2 ≤ 4304)
    (off : ∀ r ∈ os, ∀ i : Fin 32, r.2 ≤ (80#64 + BitVec.ofNat 64 i.val - r.1).toNat) :
    HeapScript heap (sp + 80#64) data cap out := by
  have clear := StackBlock.clearSpot sp 80 32 off
  refine object.after keep clear ?_
  rcases object.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
  · exact fun r mem i lt => clear r mem i (by omega)
  · refine Clear.apart (r := (data, out.length)) fun r mem => ?_
    exact (((h.work.away (data, cap) (by simp [scriptBlocks_some some])).mono
      (.head block.fits)).mono_right ((deleteFrame sp fit r mem).trans frame.inside)).symm

/-- The registers of the copy survive a call. -/
theorem DeleteCopy.same {t : Nat → Word} {n : Nat} (h : DeleteCopy r q src n)
    (same : ∀ j ∈ calleeSaved, t j = r j) : DeleteCopy t q src n := by
  rw [calleeSaved_all] at same
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := same
  have kept := h.kept
  simp only [List.forall_mem_cons] at kept
  refine ⟨r3.trans h.first, r5.trans h.count, r12.trans h.last, ?_⟩
  simp only [List.forall_mem_cons]
  exact ⟨r13.trans kept.1, r14.trans kept.2.1, r15.trans kept.2.2.1, by simp⟩

/-- What the scan knows after a token was kept. -/
def Appended (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine : List (Word × Nat)) (k total : Nat) (g q : Nat → Word)
    (sp fs back script cur : Word) (out : List UInt8) (v : State) : Prop :=
  ∃ d c news steps, CallSite sp fs v.regs (delete + 265) v ∧
    (∀ j ∈ [13, 14, 15], v.regs j = q j) ∧ (∀ b ∈ scriptBlocks d c, b ∈ news) ∧
    GrowthLeft total c steps ∧
    DeleteMemory H S base start (scriptBlocks d c ++ mine) news (k + steps) g sp fs back script
      cur v.mem ∧ DeleteResult v.mem sp d c out

/-- The call of memmove that moves nothing, and the copy after it. -/
private theorem deleteLand (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news (k + steps) g sp fs
      back script cur u.mem)
    (known : ∀ b ∈ scriptBlocks data cap, b ∈ news)
    (object : HeapScript u.mem (sp + 80#64) data cap out) (left : GrowthLeft total cap steps)
    (call : Calling sp fs r m (HeapService.move).base (delete + 209) u)
    (df : u.directionFlag = false) (zero : u.regs 2 = 0) (copy : DeleteCopy r q src new.length)
    (place : readLE u.mem sp 8 = data + word out.length)
    (fits : ScriptFits cap (out.length + new.length))
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Appended H S base start mine k total g q sp fs back script cur (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  refine h.slide ses frame call df (by decide) zero fun v site keep mem => ?_
  refine deleteStore ses frame mem known (h.object object frame keep (by decide) (by decide))
    site.pc ⟨rfl, site.top, fun _ _ => rfl, site.tls, site.direction⟩ (copy.same site.kept) ?_
    fits (kept.source ses mem) fun w here same mem result =>
      next w ⟨data, cap, news, steps, here, same, known, left, mem, result⟩
  have clear := StackBlock.clearSpot (os := [(18446744073709547512#64, 4096)]) sp 0 8 (by decide)
  have := keep.read clear
  rw [show sp + 0 = sp from BitVec.add_zero sp] at this
  exact this.trans place

/-- The inline result has room. -/
private theorem deleteRoom (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news (k + steps) g sp fs
      back script cur u.mem)
    (known : ∀ b ∈ scriptBlocks data cap, b ∈ news)
    (object : HeapScript u.mem (sp + 80#64) data cap out) (left : GrowthLeft total cap steps)
    (path : CheckedTrace p u w) (df : u.directionFlag = false)
    (call : Calling sp fs w.regs m (HeapService.move).base (delete + 209) w)
    (keep : Changes (spots sp [(0, 8)]) u.mem m) (zero : w.regs 2 = 0)
    (copy : DeleteCopy w.regs q src new.length)
    (place : readLE m sp 8 = data + word out.length)
    (fits : ScriptFits cap (out.length + new.length))
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Appended H S base start mine k total g q sp fs back script cur (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  have link := call.changes (os := [(0, 8), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  refine .code path (deleteLand ses frame (h.stores frame link (by decide) (by decide) (by decide)
    (by decide)) known (h.object object frame link (by decide) (by decide)) left call
    (path.direction.trans df) zero copy ?_ fits kept next)
  rw [call.mem, linkSlot_eq, StackReads.topSkips _ (by decide)]
  exact place

/-- The inline result moves to its first block. -/
private theorem deleteFirst {rest : Nat} (ses : Session p H lib S base fs)
    (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start mine news (k + (rest + 1)) g sp fs back script cur u.mem)
    (result : DeleteResult u.mem sp (sp + 80#64) 0 out)
    (left : GrowthLeft total 0 (rest + 1)) (path : CheckedTrace p u w)
    (df : u.directionFlag = false)
    (call : Calling sp fs w.regs m (HeapService.malloc).base (delete + 698) w)
    (keep : Changes (spots sp [(0, 4), (32, 4)]) u.mem m)
    (copy : DeleteCopy w.regs q src new.length)
    (big : 28 < out.length + new.length) (limit : slack (out.length + new.length) ≤ heapLimit)
    (count : w.regs 7 = word (slack (out.length + new.length)))
    (want : readLE m sp 4 = word (slack (out.length + new.length)))
    (many : readLE m (sp + 32#64) 4 = word new.length)
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Appended H S base start mine k total g q sp fs back script cur (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨short, field⟩ : out.length ≤ 28 ∧ readLE u.mem (sp + 8#64) 4 = word out.length := by
    refine ⟨?_, result.spill⟩
    rcases result.script.form with ⟨short, -⟩ | ⟨bad, -⟩ <;> omega
  have large : 28 < slack (out.length + new.length) := by unfold slack; omega
  have wide : slack (out.length + new.length) < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  have link := call.changes (os := [(0, 4), (32, 4), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  have memw := h.stores frame link (by decide) (by decide) (by decide) (by decide)
  have bytesw : ShaReply.argument w.mem (sp + 80#64) (word out.length) = out := by
    refine (link.argument ?_).trans result.script.bytes
    rw [Counts.value (by omega)]
    exact fun r mem i lt => StackBlock.clearSpot sp 80 32 (by decide) r mem i (by omega)
  refine .code path (memw.request ses frame call (path.direction.trans df) (by decide) count
    (by omega) limit fun v site grant mem2 => ?_)
  -- the block is new, and the frame is unchanged
  have low : ∀ r ∈ [callRange sp], r = callRange sp ∨ Apart r S := by simp
  obtain ⟨-, -, want1⟩ := memw.slot frame grant.keeps low 0 4 (by decide) (by decide)
  obtain ⟨-, -, many1⟩ := memw.slot frame grant.keeps low 32 4 (by decide) (by decide)
  obtain ⟨-, -, field1⟩ := memw.slot frame grant.keeps low 8 4 (by decide) (by decide)
  obtain ⟨own1, clear1, -⟩ := memw.slot frame grant.keeps low 80 32 (by decide) (by decide)
  have value : (word out.length).toNat = out.length := Counts.value (by omega)
  have bytes1 : ShaReply.argument v.mem (sp + 80#64) (word out.length) = out := by
    refine (grant.keeps.argument ?_ ?_).trans bytesw
    · rw [value]
      exact own1.head _ (by omega)
    · rw [value]
      exact fun r mem i lt => clear1 r mem i (by omega)
  have skipw (o : Word) (off : ∀ i : Fin 4, 8 ≤ (o + BitVec.ofNat 64 i.val -
      18446744073709551608#64).toNat) : readLE w.mem (sp + o) 4 = readLE m (sp + o) 4 := by
    rw [call.mem, linkSlot_eq, StackReads.skip _ _ off]
  rw [show sp + (0 : Word) = sp from BitVec.add_zero sp] at want1
  have wantw : readLE w.mem sp 4 = readLE m sp 4 := by
    rw [call.mem, linkSlot_eq, StackReads.topSkips _ (by decide)]
  have want2 := want1.trans (wantw.trans want)
  have many2 := many1.trans ((skipw 32 (by decide)).trans many)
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
  have most : new.length ≤ 40000 := by
    have : heapLimit = 57344 := rfl
    unfold slack at limit
    omega
  obtain ⟨-, t3, path3, pc3, tls3, same3, r32, r30, r31, r310, copied⟩ :=
    deletePieces (f := f2) (fs := fs2) linked room top2 rfl want2 many2 field2 short (by omega)
      (by omega) grant.nonzero (writable.head _ le)
      ((away.mono_right (frame.slot 80 32 (by decide))).heads le (by omega))
      ((away.mono_right (frame.slot 8 4 (by decide))).heads le le_rfl)
  have linked3 := linked.trace path3
  have field3 : readLE t3.mem (sp + 8#64) 4 = word out.length :=
    (copied.changes.read (.single ((away.mono_right (frame.slot 8 4 (by decide))).heads le
      le_rfl))).trans field2
  have copy3 : DeleteCopy t3.regs q src new.length :=
    (copy.same same2).same fun j mem => same3 j (List.mem_cons_of_mem _ mem)
  obtain ⟨pc3', r3, f3, m3, fs3⟩ := t3
  dsimp only at *
  subst pc3 tls3
  obtain ⟨-, t4, path4, heap, copy4, call4, zero, place, ptr, cap4, size, keep4⟩ :=
    deleteFilled (f := f3) (fs := fs3) linked3 room ((same3 4 (by simp)).trans top2) copy3 r32 r30
      r31 r310 field3 short (by omega) (by omega)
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
  refine .code path (deleteLand (data := r2 0) (cap := slack (out.length + new.length))
    (steps := rest) ses frame (by rw [blocks]; exact mem4) (by simp [blocks]) object4
    (left.next (by omega)) call4 (path.direction.trans df2) zero copy4 ?_
    (.inr ⟨large, by unfold slack; omega⟩) kept next)
  rw [call4.mem, linkSlot_eq, StackReads.topSkips _ (by decide)]
  exact place

/-- A full block is replaced by a larger one. -/
private theorem deleteNext {rest : Nat} (ses : Session p H lib S base fs)
    (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start ((data, cap) :: mine) news (k + (rest + 1)) g sp fs back
      script cur u.mem)
    (known : (data, cap) ∈ news) (result : DeleteResult u.mem sp data cap out) (some : 28 < cap)
    (left : GrowthLeft total cap (rest + 1)) (path : CheckedTrace p u w)
    (df : u.directionFlag = false)
    (call : Calling sp fs w.regs m (HeapService.realloc).base (delete + 625) w)
    (keep : Changes (spots sp [(0, 12), (32, 16)]) u.mem m)
    (copy : DeleteCopy w.regs q src new.length)
    (big : cap < out.length + new.length) (limit : slack (out.length + new.length) ≤ heapLimit)
    (block : w.regs 7 = data) (count : w.regs 6 = word (slack (out.length + new.length)))
    (want : readLE m (sp + 8#64) 4 = word (slack (out.length + new.length)))
    (many : readLE m (sp + 32#64) 4 = word new.length)
    (old : readLE m (sp + 40#64) 8 = word out.length)
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Appended H S base start mine k total g q sp fs back script cur (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  have form : ScriptBlock u.mem (sp + 80#64) data cap out.length := by
    rcases result.script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · omega
    · exact block
  have large : 28 < slack (out.length + new.length) := by unfold slack; omega
  have wide : slack (out.length + new.length) < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  have most : new.length ≤ 40000 := by
    have : heapLimit = 57344 := rfl
    unfold slack at limit
    omega
  have le : out.length ≤ slack (out.length + new.length) := by unfold slack; omega
  have link := call.changes (os := [(0, 12), (32, 16), (18446744073709551608#64, 8)])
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
  obtain ⟨-, -, want1⟩ := memw.slot frame grant.keeps low 8 4 (by decide) (by decide)
  obtain ⟨-, -, many1⟩ := memw.slot frame grant.keeps low 32 4 (by decide) (by decide)
  obtain ⟨-, -, old1⟩ := memw.slot frame grant.keeps low 40 8 (by decide) (by decide)
  obtain ⟨-, -, size1⟩ := memw.slot frame grant.keeps low 108 4 (by decide) (by decide)
  have skipw (o : Word) (n : Nat) (off : ∀ i : Fin n, 8 ≤ (o + BitVec.ofNat 64 i.val -
      18446744073709551608#64).toNat) : readLE w.mem (sp + o) n = readLE m (sp + o) n := by
    rw [call.mem, linkSlot_eq, StackReads.skip _ _ off]
  have want2 := want1.trans ((skipw 8 4 (by decide)).trans want)
  have many2 := many1.trans ((skipw 32 4 (by decide)).trans many)
  have old2 := old1.trans ((skipw 40 8 (by decide)).trans old)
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
    deleteExtended (f := f2) (fs := fs2) linked room top2 (copy.same same2) rfl grant.nonzero
      want2 many2 old2 wide (by omega)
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
  refine .code path4 (deleteLand (data := r2 0) (cap := slack (out.length + new.length))
    (steps := rest) ses frame (by rw [blocks]; exact mem4) (by simp [blocks]) object4
    (left.next (by omega)) call4 (path4.direction.trans df2) zero copy4 ?_
    (.inr ⟨large, by unfold slack; omega⟩) kept next)
  rw [call4.mem, linkSlot_eq, StackReads.topSkips _ (by decide)]
  exact place

/-- One kept token is appended to the new script. -/
theorem deleteInsert (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news (k + steps) g sp fs back
      script cur u.mem)
    (known : ∀ b ∈ scriptBlocks data cap, b ∈ news) (result : DeleteResult u.mem sp data cap out)
    (left : GrowthLeft total cap steps) (fit : out.length + new.length ≤ total)
    (limit : slack total ≤ heapLimit)
    (pc : u.pc = if cap = 0 then delete + 149 else delete + 451)
    (site : CallSite sp fs u.regs u.pc u) (first : u.regs 3 = src)
    (size : u.regs 6 = word (sizeField cap out.length)) (last : cur = src + word new.length)
    (end_ : cap ≠ 0 → u.regs 12 = cur) (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Appended H S base start mine k total g u.regs sp fs back script cur (out ++ new)
      v → Served p lib post v) : Served p lib post u := by
  have room := frame.room ses (by decide)
  have linked := ses.code h.work
  have lim : heapLimit = 57344 := rfl
  have all : slack (out.length + new.length) ≤ heapLimit := by
    unfold slack at limit ⊢
    omega
  have most : total ≤ 40000 := by unfold slack at limit; omega
  have h0 := h
  have r0 := result
  obtain ⟨-, top, -, tls, df⟩ := site
  obtain ⟨pc0, r, f, m0, fs0⟩ := u
  dsimp only at *
  subst tls
  rcases result.script.form with ⟨short, rfl, rfl, -⟩ | ⟨some, block⟩
  · obtain rfl : pc0 = delete + 149 := pc
    have size0 : r 6 = word out.length := size
    have spill0 : readLE m0 (sp + 8#64) 4 = word out.length := result.spill
    have ref : readLE m0 (sp + 24#64) 8 = sp + 80#64 := h.args (24, sp + 80#64) (by
      simp [deleteArgs])
    obtain ⟨-, w, path, heap, copy, ⟨fits, call, zero, place, keep⟩ |
        ⟨big, call, count, want, many, keep⟩⟩ :=
      deleteInline (f := f) (fs := fs0) (n := new.length) linked room top first size0
        (h.iter.trans last) spill0 ref short (by omega)
    · exact deleteRoom ses frame h0 known result.script left path df call keep zero copy place
        (.inl ⟨rfl, fits⟩) kept next
    · obtain ⟨rest, rfl⟩ := left.some (by omega)
      exact deleteFirst ses frame h0 r0 left path df call keep copy big all count want many kept
        next
  · obtain rfl : pc0 = delete + 451 := pc.trans (ite_eq_right (by omega))
    have field : readLE m0 (sp + 8#64) 4 = word (out.length + 29) := by
      rw [result.spill, sizeField, ite_eq_right (by omega)]
    have cap88 := block.room
    rw [BitVec.add_assoc] at cap88
    have small := block.small
    have fits := block.fits
    obtain ⟨-, w, path, heap, copy, ⟨fits, call, zero, place, keep⟩ |
        ⟨big, call, arg, count, want, many, old, keep⟩⟩ :=
      deleteExternal (f := f) (fs := fs0) (n := new.length) linked room top first
        ((end_ (by omega)).trans last) field block.ptr cap88 some small fits (by omega) (by omega)
    · exact deleteRoom ses frame h0 known result.script left path df call keep zero copy place
        (.inr ⟨some, fits⟩) kept next
    · obtain ⟨rest, rfl⟩ := left.some (by omega)
      rw [scriptBlocks_some some] at h0 known
      exact deleteNext ses frame h0 (known _ (by simp)) r0 some left path df call keep copy big
        all arg count want many old kept next

end BtcLean.Impl.ISA.X86.CheckSig
