import BtcLean.Impl.ISA.HeapScriptAppend
import BtcLean.Impl.ISA.X86.CheckSigDeleteBody
import BtcLean.Impl.ISA.X86.CheckSigDeleteCopy

/-!
  # Copying one kept token on x86-64

  After its storage has room, the new script counts the kept bytes and
  receives them. The scan then continues at the iterator.

  Checked claims:
  * The new script ends with the kept bytes.
  * The spilled size field equals the stored one.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap start : Memory} {fs sp back script data src cur : Word}
  {mine news os : List (Word × Nat)} {k n cap : Nat} {g q : Nat → Word} {u : State}
  {post : State → Prop} {out new : List UInt8}

/-- The new script object and its spilled size field. -/
structure DeleteResult (m : Memory) (sp data : Word) (cap : Nat) (out : List UInt8) : Prop where
  /-- The object. -/
  script : HeapScript m (sp + 80#64) data cap out
  /-- The spill at +8. -/
  spill : readLE m (sp + 8#64) 4 = word (sizeField cap out.length)

/-- Bytes that a step may copy while the frame and the result change. -/
structure DeleteSource (p : Permissions) (m : Memory) (sp src data : Word) (cap : Nat)
    (new : List UInt8) : Prop where
  /-- They can be read. -/
  read : UserSpan p.readable src new.length
  /-- They are not in the frame. -/
  frame : Apart (deleteRange sp) (src, new.length)
  /-- They are not in the new script's block. -/
  block : 28 < cap → Apart (data, cap) (src, new.length)
  /-- Their values. -/
  bytes : ShaReply.argument m src (word new.length) = new

/-- The object lies in the frame. -/
theorem deleteObject (sp : Word) : Part (sp + 80#64, 32) (deleteRange sp) :=
  deleteFrame sp (os := [(80, 32)]) (by decide) _ (by simp [spots])

/-- The kept bytes are counted and copied. -/
theorem deleteStore (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news k g sp fs back script
      cur u.mem)
    (known : ∀ b ∈ scriptBlocks data cap, b ∈ news)
    (object : HeapScript u.mem (sp + 80#64) data cap out)
    (pc : u.pc = delete + 209)
    (site : CallSite sp fs u.regs u.pc u) (copy : DeleteCopy u.regs q src new.length)
    (place : readLE u.mem sp 8 = data + word out.length)
    (fits : ScriptFits cap (out.length + new.length))
    (source : DeleteSource p u.mem sp src data cap new)
    (next : ∀ v, CallSite sp fs v.regs (delete + 265) v → (∀ j ∈ [13, 14, 15], v.regs j = q j) →
      DeleteMemory H S base start (scriptBlocks data cap ++ mine) news k g sp fs back script
        cur v.mem → DeleteResult v.mem sp data cap (out ++ new) → Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses (by decide)
  have short := object.short
  have fit : out.length + new.length < 2 ^ 31 := by
    rcases fits with ⟨-, le⟩ | ⟨some, le⟩
    · omega
    · rcases object.form with ⟨-, -, rfl, -⟩ | ⟨-, block⟩
      · omega
      · exact lt_of_le_of_lt le block.small
  have total : sizeField cap out.length + new.length =
      sizeField cap (out.length + new.length) := by
    unfold sizeField
    split <;> omega
  have bound : sizeField cap (out.length + new.length) < 2 ^ 32 := by
    unfold sizeField
    split <;> omega
  have own := deleteObject sp
  have away (some : 28 < cap) : Apart (data, cap) S :=
    h.work.away _ (by simp [scriptBlocks_some some])
  obtain ⟨r, mem, part⟩ := object.tail_part fits
  have inside : ∃ b ∈ S :: (scriptBlocks data cap ++ mine),
      Part (data + word out.length, new.length) b := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨S, by simp, part.trans (own.trans frame.inside)⟩
    · exact ⟨r, by simp [mem], part⟩
  have write : UserSpan p.writable (data + word out.length) new.length :=
    ses.writable h.work (r := (data + word out.length, new.length)) inside (by dsimp only; omega)
  have apart : Apart (data + word out.length, new.length) (src, new.length) := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact source.frame.mono (part.trans own)
    · rcases object.form with ⟨-, -, rfl, -⟩ | ⟨some, -⟩
      · simp [scriptBlocks] at mem
      · rw [scriptBlocks_some some, List.mem_singleton] at mem
        exact (mem ▸ source.block some).mono part
  have field : readLE u.mem (sp + 108#64) 4 = word (sizeField cap out.length) := by
    have := object.field
    rwa [BitVec.add_assoc] at this
  obtain ⟨-, top, -, tls, df⟩ := site
  obtain ⟨pc0, r0, f, m0, fs0⟩ := u
  dsimp only at *
  subst tls pc
  -- the count
  obtain ⟨-, t1, path1, pc1, tls1, top1, kept1, regs1, spill1, field1, keep1⟩ :=
    deleteCount (f := f) (fs := fs0) (ses.code h.work) room top copy place field
      (by rw [total]; exact bound)
  rw [total] at spill1 field1
  have m1 : DeleteMemory H S base start (scriptBlocks data cap ++ mine) news k g sp fs0 back
      script cur t1.mem := by
    refine h.touch frame keep1 fun r mem => ?_
    simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl .refl
    · exact .inr (.inl (.offsets (by decide)))
  -- the loop and the second spill
  obtain ⟨t2, path2, pc2, tls2, kept2, spill2, mid, copied, last⟩ : ∃ t2, CheckedTrace p t1 t2 ∧
      t2.pc = delete + 265 ∧ t2.fsBase = fs0 ∧
      (∀ j ∈ [4, 13, 14, 15], t2.regs j = t1.regs j) ∧
      readLE t2.mem (sp + 8#64) 4 = word (sizeField cap (out.length + new.length)) ∧
      ∃ mid, ByteCopy t1.mem mid (data + word out.length) src new.length new.length ∧
        Changes [(sp + 8#64, 4)] mid t2.mem := by
    by_cases none : new.length = 0
    · refine ⟨t1, .refl, pc1.trans (ite_eq_left none), tls1, fun _ _ => rfl, spill1, t1.mem, ?_,
        .refl⟩
      rw [none]
      exact .start
    obtain ⟨regs3, regs11, regs0, regs12⟩ := regs1 none
    have linked1 := ses.code m1.work
    obtain ⟨pc1', r1, f1, m1', fs1⟩ := t1
    dsimp only at *
    obtain rfl : pc1' = delete + 240 := pc1.trans (ite_eq_right none)
    subst tls1
    obtain ⟨-, t2, path2, pc2, tls2, copied, kept2⟩ := deleteLoop (f := f1) (fs := fs1) linked1
      regs3 regs11 regs0 regs12 (by omega) (by omega) source.read write apart.reads
    have linked2 := linked1.changes copied.changes fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact write
    have gap2 : Apart (data + word out.length, new.length) (sp + 108#64, 4) := by
      have far := object.tail_field fits fun some => (away some).mono_right
        (own.trans frame.inside)
      rwa [BitVec.add_assoc] at far
    have field2 := (copied.changes.read (.single gap2.reads)).trans field1
    obtain ⟨pc2', r2, f2, m2, fs2⟩ := t2
    dsimp only at *
    subst pc2 tls2
    obtain ⟨-, t3, path3, pc3, tls3, kept3, mem3⟩ := deleteRefresh (f := f2) (fs := fs2) linked2
      room ((kept2 4 (by simp)).trans top1) field2 bound
    refine ⟨t3, path2.trans path3, pc3, tls3, fun j mem => (kept3 j mem).trans (kept2 j mem), ?_,
      m2, copied, ?_⟩
    · rw [mem3, StackReads.four, Counts.low bound]
    · rw [mem3]
      exact .store (base := sp + 8#64) (size := 4) (off := 0) (by simp) (by decide) (by simp) _ _
  -- the new object
  have spillPart : Part (sp + 8#64, 4) (deleteRange sp) :=
    deleteFrame sp (os := [(8, 4)]) (by decide) _ (by simp [spots])
  have sizePart : Part (sp + 108#64, 4) (sp + 80#64, 32) := .offsets (by decide)
  have gapObject : Apart (sp + 8#64, 4) (sp + 80#64, 32) := slots_apart sp (by decide)
  have gapBlock (some : 28 < cap) : Apart (sp + 8#64, 4) (data, cap) :=
    ((away some).mono_right (spillPart.trans frame.inside)).symm
  have gapTail : Apart (sp + 8#64, 4) (data + word out.length, new.length) := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact gapObject.mono_right part
    · rcases object.form with ⟨-, -, rfl, -⟩ | ⟨some, -⟩
      · simp [scriptBlocks] at mem
      · rw [scriptBlocks_some some, List.mem_singleton] at mem
        exact (mem ▸ gapBlock some).mono_right part
  have gapSize : Apart (data + word out.length, new.length) (sp + 108#64, 4) := by
    have far := object.tail_field fits fun some => (away some).mono_right (own.trans frame.inside)
    rwa [BitVec.add_assoc] at far
  have value : (word new.length).toNat = new.length := Counts.value (by omega)
  have keep2 : Changes [(sp + 8#64, 4), (data + word out.length, new.length)] t1.mem t2.mem :=
    (copied.changes.mono (by simp)).trans (last.mono (by simp))
  have whole : Changes [(sp + 8#64, 4), (sp + 80#64 + 28#64, 4),
      (data + word out.length, new.length)] m0 t2.mem := by
    rw [BitVec.add_assoc]
    exact (keep1.mono (by simp [spots])).trans (keep2.mono (by simp))
  have size : readLE t2.mem (sp + 80#64 + 28#64) 4 =
      word (sizeField cap (out.length + new.length)) := by
    rw [BitVec.add_assoc]
    refine (last.read (.single ?_)).trans ((copied.changes.read (.single gapSize.reads)).trans
      field1)
    exact (gapObject.mono_right sizePart).reads
  have tail : ShaReply.argument t2.mem (data + word out.length) (word new.length) = new := by
    refine (last.argument (.single (value.symm ▸ gapTail.reads))).trans
      ((copied.argument (by omega)).trans (Eq.trans (keep1.argument ?_) source.bytes))
    rw [value]
    exact Clear.apart (r := (src, new.length)) fun r mem =>
      source.frame.mono (deleteFrame sp (by decide) r mem)
  have result := object.append_beside fits
    (fun some => (away some).mono_right (own.trans frame.inside)) gapObject gapBlock whole size tail
  have m2 := m1.touch frame keep2 fun r mem' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem'
    rcases mem' with rfl | rfl
    · exact .inl .refl
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr (.inl part)
      · exact .inr (.inr ⟨r, by simp [mem], known r mem, part⟩)
  have path := path1.trans path2
  refine .code path (next t2 ⟨pc2, (kept2 4 (by simp)).trans top1, fun _ _ => rfl, tls2,
    CheckedTrace.direction path |>.trans df⟩ (fun j mem => (kept2 j (by simp_all)).trans
      (kept1 j mem)) m2 ⟨result, ?_⟩)
  rwa [List.length_append]

end BtcLean.Impl.ISA.X86.CheckSig
