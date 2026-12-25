import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.RV64.CoreDeleteBody

/-!
  # Kept bytes in FindAndDelete on RV64

  The bytes that the scan keeps belong to the caller. The function counts
  them in the size field of the new script and copies them behind its end.

  Checked claims:
  * The caller's bytes can be copied at any point of the scan.
  * After the copy the new script ends with the kept bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open X86 (Counts.value Counts.low)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m m1 m2 start : Memory} {sp cell back data src cur : Word}
  {mine news : List (Word × Nat)} {k cap : Nat} {g : Nat → Word} {out new : List UInt8}

/-- Bytes of the old script that the deletion keeps. They lie on the stack
or in a block that is not the new script's. -/
structure DeleteKept (H : Heap (Data p)) (S : Word × Nat) (start : Memory)
    (mine : List (Word × Nat)) (sp src : Word) (new : List UInt8) : Prop where
  /-- Where they are. -/
  inside : ∃ b ∈ S :: mine, Part (src, new.length) b
  /-- They are not in the frame. -/
  frame : Apart (deleteRange sp) (src, new.length)
  /-- They were in use at the start. -/
  own : H.Owned start src new.length
  /-- Their values. -/
  bytes : ShaReply.argument start src (word new.length) = new
  /-- Counts are small. -/
  small : new.length < 2 ^ 29

/-- What the copy of the kept bytes to `dst` needs. -/
structure DeletePlace (p : Permissions) (m : Memory) (sp src dst : Word) (new : List UInt8) :
    Prop where
  /-- The bytes can be read. -/
  read : Span p.readable src new.length
  /-- The new place can be written. -/
  write : Span p.writable dst new.length
  /-- The two ranges do not overlap. -/
  apart : Apart (dst, new.length) (src, new.length)
  /-- The new place misses the size field. -/
  gap : Apart (dst, new.length) (sp + 100#64, 4)
  /-- The values of the bytes. -/
  bytes : ShaReply.argument m src (word new.length) = new

/-- The place behind the new script is ready for the kept bytes. -/
theorem DeleteMemory.place (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (h : DeleteMemory H S base start mine news k g sp cell back cur data cap out m)
    (fits : ScriptFits cap (out.length + new.length))
    (kept : DeleteKept H S start mine sp src new) :
    DeletePlace p m sp src (data + word out.length) new := by
  have value : (word new.length).toNat = new.length :=
    Counts.value (by have := kept.small; omega)
  have object := deletePart sp 72 32 (by decide)
  obtain ⟨b, own, part⟩ := kept.inside
  have own2 : b ∈ S :: (scriptBlocks data cap ++ mine) := by
    rcases List.mem_cons.mp own with rfl | own <;> simp [*]
  have far (some : 28 < cap) : Apart (data, cap) (src, new.length) := by
    rcases List.mem_cons.mp own with rfl | own
    · exact (h.away some).mono_right part
    · have apart := h.frame.work.apart
      rw [scriptBlocks_some some, List.singleton_append] at apart
      exact ((List.pairwise_cons.mp apart).1 b own).mono_right part
  have gap := h.object.tail_field fits fun some => (h.away some).mono_right
    (object.trans frame.inside)
  rw [BitVec.add_assoc] at gap
  obtain ⟨r, mem, inside⟩ := h.object.tail_part fits
  refine ⟨ses.readable h.frame.work (r := (src, new.length)) ⟨b, own2, part⟩,
    ses.writable h.frame.work (r := (data + word out.length, new.length)) ?_, ?_, gap,
    (h.frame.trail.keeps.argument (value.symm ▸ kept.own)
      (.single (value.symm ▸ kept.frame.reads))).trans kept.bytes⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨S, by simp, inside.trans (object.trans frame.inside)⟩
    · exact ⟨r, by simp [mem], inside⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact kept.frame.mono (inside.trans object)
    · rcases h.object.form with ⟨-, -, rfl, -⟩ | ⟨some, -⟩
      · simp [scriptBlocks] at mem
      · rw [scriptBlocks_some some, List.mem_singleton] at mem
        exact (mem ▸ far some).mono inside

/-- The new script ends with the copied bytes. -/
theorem DeleteMemory.append (frame : StackFrame S 4096 224 sp)
    (h : DeleteMemory H S base start mine news k g sp cell back cur data cap out m)
    (fits : ScriptFits cap (out.length + new.length))
    (small : sizeField cap out.length + new.length < 2 ^ 31)
    (ready : DeletePlace p m sp src (data + word out.length) new)
    (kept : Apart (deleteRange sp) (src, new.length))
    (count : m1 = storeLE 4 m (sp + 100#64) (word (sizeField cap out.length + new.length)))
    (copied : ByteCopy m1 m2 (data + word out.length) src new.length new.length) :
    DeleteMemory H S base start mine news k g sp cell back cur data cap (out ++ new) m2 := by
  have total : sizeField cap out.length + new.length = sizeField cap (out.length + new.length) := by
    unfold sizeField
    split <;> omega
  have value : (word new.length).toNat = new.length := Counts.value (by omega)
  have object := deletePart sp 72 32 (by decide)
  have one : Changes [(sp + 100#64, 4)] m m1 := by
    rw [count]
    exact .store (List.mem_singleton.mpr rfl) (off := 0) (by decide) (by simp) _ _
  have both : Changes [(sp + 100#64, 4), (data + word out.length, new.length)] m m2 :=
    (one.mono (by simp)).trans (copied.changes.mono (by simp))
  have size : readLE m1 (sp + 100#64) 4 = word (sizeField cap (out.length + new.length)) := by
    rw [count, X86.StackReads.four, Counts.low (by omega), total]
  refine ⟨h.frame.touch frame both fun r mem => ?_, h.known,
    h.object.append fits (fun some => (h.away some).mono_right (object.trans frame.inside))
      (by rw [BitVec.add_assoc]; exact both) ?_ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (.offsets (by decide))
    · obtain ⟨r, mem, inside⟩ := h.object.tail_part fits
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl inside
      · exact .inr ⟨r, by simp [mem], h.known r mem, inside⟩
  · rw [BitVec.add_assoc]
    exact (copied.changes.read (.single ready.gap.reads)).trans size
  · refine (copied.argument (by omega)).trans ((one.argument ?_).trans ready.bytes)
    rw [value]
    exact .single (kept.mono (deletePart sp 100 4 (by decide))).reads

end BtcLean.Impl.ISA.RV64.CoreSpend
