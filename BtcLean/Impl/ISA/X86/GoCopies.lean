import BtcLean.Impl.ISA.LegacyBuffer
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.Spend.DeletionWalk
import BtcLean.Impl.ISA.X86.GoKept

/-!
  # The runtime move of bytes on x86-64

  Go code calls runtime.memmove to append bytes to a slice. The move uses no
  stack, and it stores nothing outside its destination.

  Checked claims:
  * After an append the buffer holds its old contents and then the new bytes.
  * The routine that appends keeps its frame and its inputs.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every move between permitted ranges. The destination
does not hold the return address. -/
def Copies (p : Permissions) (lib : Library) (H : GoHeap) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H 0 8 btcdAMD64MemmoveBase btcdAMD64Memmove I start s →
    Span p.readable (s.regs 3) (s.regs 1).toNat → Span p.writable (s.regs 0) (s.regs 1).toNat →
    Span (StackArea.mk (s.regs 4) 0 8).Off (s.regs 0) (s.regs 1).toNat →
    Answers lib s fun t => Back s t ∧
      t.mem = LegacyBuffer.move s.mem (s.regs 0) (s.regs 3) (s.regs 1)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret buf src : Word}
  {depth cost size : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State}
  {out chunk : List UInt8} {post : State → Prop}

/-- A part of a slice. -/
theorem _root_.BtcLean.Impl.ISA.Source.part {a : StackArea} {n : Nat}
    (h : Source p H a m src n) (off k : Nat) (fits : off + k ≤ n) :
    Source p H a m (src + word off) k :=
  ⟨h.1.field off k fits, h.2.1.field off k fits, h.2.2.field off k fits⟩

/-- An interval of a stored script. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Deletion.Stored.interval {code : List UInt8} {cut pos : Nat}
    (h : Stored src code m) (inside : pos ≤ code.length) :
    Stored (src + word cut) (Spend.scriptChunk code cut pos) m := by
  intro i hi
  have size := hi
  rw [Spend.scriptChunk_length inside] at size
  rw [Spend.scriptChunk_get hi (by omega), BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact h (cut + i) (by omega)

/-- A routine appends bytes to a buffer that it owns. -/
theorem Kept.append (copies : Copies p lib H) (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64MemmoveBase ret sp g m u)
    (text : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)) (deep : 8 ≤ depth)
    (canonical : ret.toNat < 2 ^ 47)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I buf size m)
    (free : ∀ i, i < size → ¬H.live first (buf + word i)) (stored : Stored buf out m)
    (dstAt : u.regs 0 = buf + word out.length) (srcAt : u.regs 3 = src)
    (sizeAt : u.regs 1 = word chunk.length) (room : out.length + chunk.length ≤ size)
    (narrow : size < 2 ^ 63)
    (source : Source p H ⟨sp, depth, L.top⟩ m src chunk.length) (bytes : Stored src chunk m)
    (next : ∀ t, Runs ret sp g t → Kept p H L sp g depth I start first l cost t.mem →
      GoOwned p H ⟨sp, depth, L.top⟩ I buf size t.mem → Stored buf (out ++ chunk) t.mem →
      Served p lib post t) : Served p lib post u := by
  have hidden := at_.hidden h.frame deep
  have small : out.length + chunk.length < 2 ^ 64 := by omega
  have count : (u.regs 1).toNat = chunk.length := by
    rw [sizeAt, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have keep {b : Word} {x : List UInt8} (safe : Span (H.Safe sp m) b x.length)
      (held : Stored b x m) : Stored b x u.mem := fun i hi =>
    (hidden.kept _ (safe.2 i hi) fun _ mem => by cases mem).trans (held i hi)
  have safe : Span (H.Safe sp m) buf out.length :=
    ⟨by have := own.read.1; omega, fun i hi => own.safe.2 i (by omega)⟩
  have own' := at_.owned h.frame (d := 0) (slots := 8) deep (by omega) own
  refine (copies I start u (at_.enter h.frame text deep (by omega) canonical)
    (by rw [srcAt, count]; exact source.1)
    (by rw [dstAt, count]; exact own.write.field _ _ room)
    (by rw [dstAt, count]; exact own'.off.field _ _ room)).run fun t ⟨back, mem⟩ => ?_
  rw [dstAt, srcAt] at mem
  have writes : Changes [(buf, size)] u.mem t.mem := by
    rw [mem]
    have moved := LegacyBuffer.move_frame u.mem (buf + word out.length) src (u.regs 1)
    rw [count] at moved
    exact Changes.framed (fun a k gap => moved a k (gap.storeField _ _ room))
      (List.mem_singleton_self _)
  have mid : Kept p H L sp g depth I start first l cost u.mem := by
    simpa using h.step (rs := []) hidden (fun q mem => ⟨(h.inside q mem), nofun⟩) nofun
  have owned := own.after hidden.grown
  refine next t (at_.back back) (mid.object owned free writes)
    (owned.after (owned.own (C := writerAssert) (rs := [(buf, size)])
      (List.mem_singleton_self _) writes).grown) ?_
  intro k hk
  rw [mem]
  exact LegacyBuffer.move_append (keep safe stored) (keep source.2.1 bytes) count small k hk

end BtcLean.Impl.ISA.X86
