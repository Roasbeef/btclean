import BtcLean.Impl.ISA.X86.CanonicalPushRuntime
import BtcLean.Impl.ISA.X86.EngineNested
import BtcLean.Impl.ISA.X86.ModelObjects

/-!
  # The example runtime inside canonicalDataPushScript on x86-64

  Checked claims:
  * The runtime answers the three requests of the function for every push of at most
    75 bytes.
  * The answers take at most 11 more words of the arena, and the caches of the runtime
    are valid after them.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (roots withObject)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CanonicalPush
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Services (next object ret)

variable {s t u start stop : State} {m : Memory} {n k : Nat} {b g fs src vm pair main alt : Word}
  {Q alive : Word → Prop} {r : Nat → Word} {f : Flags}

private theorem byte_reply (call : ByteCall permissions b g fs s) :
    next arena s = ret s (arena.top s.mem) (word 1) (word 1) (arena.take s.mem 1 fun _ => 0) := by
  obtain ⟨⟨pc, -⟩, kind, -⟩ := call
  unfold next
  dsimp only
  rw [pc]
  iterate 3 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, kind, show object btcdAMD64TrueTypeBase = 1 by decide]

/-- The bytes of the longer array. -/
private def longer (s : State) (n i : Nat) : BitVec 8 :=
  if i < (word (n + 1) - word n).toNat then s.mem (s.regs 0 + word i) else 0

private theorem grow_reply (few : n ≤ 75) (call : GrowCall permissions b g fs n s) :
    next arena s = ret s (arena.top s.mem) (word (n + 1)) (word (n + 1))
      (arena.take s.mem (n + 1) (longer s n)) := by
  obtain ⟨⟨pc, -⟩, len, -, more, kind, -⟩ := call
  have size : (word (n + 1)).toNat = n + 1 := by
    rw [word, BitVec.toNat_ofNat]
    omega
  unfold next
  dsimp only
  rw [pc]
  iterate 13 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, kind, ite_eq_left rfl, len, more, size]
  rfl

private theorem copy_reply (call : CopyCall permissions b g fs src n s) :
    next arena s = ret s 0 0 0 (LegacyBuffer.move s.mem (s.regs 0) src (word n)) := by
  obtain ⟨⟨pc, -⟩, from', count, -⟩ := call
  unfold next
  dsimp only
  rw [pc, ite_eq_left rfl, from', count]

/-- A new array of the arena, for a stack area above the arena. -/
private theorem room (used : arena.used m = k) (few : k + (n + 7) / 8 ≤ 0xf1fff800000)
    (busy : ∀ x, Q x → Busy k x) (high : 0x7a0000000000 ≤ b.toNat ∧ b.toNat + 104 ≤ 2 ^ 64)
    (c : Nat → BitVec 8) :
    Room permissions Q b (arena.top m) n ∧ arena.used (arena.take m n c) = k + (n + 7) / 8 ∧
      Tokenizer.Keeps Q m (arena.take m n c) ∧
      ∀ i, i < n → arena.take m n c (arena.top m + word i) = c i := by
  obtain ⟨top, after, keeps, storage, write, bytes⟩ := fresh used few busy c
  exact ⟨⟨storage, write, apart (by omega) (by omega) (.inr (by omega))⟩, after, keeps, bytes⟩

/-- The runtime answers the three requests for a push of at most 75 bytes. -/
theorem push_answers (used : arena.used start.mem = k) (enough : k + 11 ≤ 0xf1fff800000)
    (few : n ≤ 75) (busy : ∀ x, framed Q b x → Busy k x)
    (high : 0x7a0000000000 ≤ b.toNat ∧ b.toNat + 104 ≤ 2 ^ 64) :
    CanonicalPush.Runtime permissions Q respond b g fs src n start := by
  intro u run call
  have now := (frozen_used run).trans used
  obtain ⟨place, after, keeps, -⟩ := room (n := 1) now (by omega) busy high fun _ => 0
  refine ⟨_, rfl, ?_⟩
  rw [byte_reply call]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keeps⟩, place, fun v run call => ?_⟩
  have now := (frozen_used run).trans after
  obtain ⟨place, after, keeps, bytes⟩ := room (Q := framed Q b) (n := n + 1) now (by omega)
    (fun x mine => ⟨by have := (busy x mine).1; omega, (busy x mine).2⟩) high (longer v n)
  refine ⟨_, rfl, ?_⟩
  rw [grow_reply few call]
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keeps⟩, rfl, place, ?_⟩, fun w run call => ?_⟩
  · have first := bytes 0 (Nat.succ_pos n)
    have one : (word (n + 1) - word n).toNat = 1 := by
      rw [word, word, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [longer, one, ite_eq_left Nat.one_pos] at first
    have zero (x : Word) : x + word 0 = x := BitVec.add_zero x
    rw [zero, zero] at first
    exact first
  refine ⟨_, rfl, ?_⟩
  rw [copy_reply call]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩, rfl⟩

/-- A copy to a writable array changes no byte below the arena. -/
private theorem copied (call : CopyCall permissions b g fs src n s) (few : n ≤ 75) {x : Word}
    (low : x.toNat < 0x4000000) :
    LegacyBuffer.move s.mem (s.regs 0) src (word n) x = s.mem x := by
  obtain ⟨-, -, -, -, write⟩ := call
  refine ite_eq_right fun inside => ?_
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have := (write.2 (x - s.regs 0).toNat (by rw [← size]; exact inside)).2.1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  omega

private theorem same_used {heap : Memory} (same : ∀ x : Word, x.toNat < 0x4000000 → heap x = m x) :
    arena.used heap = arena.used m := by
  have same : readLE heap counter 8 = readLE m counter 8 := by
    refine Spend.TxRead.Spans.keep (P := fun x => x.toNat < 0x4000000) same ?_
    exact interval (by decide) fun x _ hi => hi.trans (by decide)
  unfold GoBump.used
  rw [show arena.slot = counter from rfl, same]

/-- After the three answers at most 11 more words are in use, and the caches are valid. -/
theorem push_place (via : CanonicalPush.Via permissions respond b g fs src n start stop)
    (used : arena.used start.mem = k) (enough : k + 11 ≤ 0xf1fff800000) (few : n ≤ 75) :
    (k ≤ arena.used stop.mem ∧ arena.used stop.mem ≤ k + 11) ∧
      writerAssert.Cached permissions arena.heap stop.mem := by
  obtain ⟨u₁, v₁, u₂, v₂, u₃, v₃, run₁, call₁, eq₁, run₂, call₂, eq₂, run₃, call₃, eq₃, last⟩ := via
  obtain rfl := Option.some.inj eq₁
  obtain rfl := Option.some.inj eq₂
  obtain rfl := Option.some.inj eq₃
  have small (n k : Nat) (few : k + (n + 7) / 8 ≤ 0xf1fff800000) {m : Memory}
      (used : arena.used m = k) :
      arena.heap.charge n ≤ arena.heap.room m := by
    change 8 * ((n + 7) / 8) ≤ 8 * (0xf1fff800000 - arena.used m)
    omega
  have now := (frozen_used run₁).trans used
  have one := arena.take_used (small 1 k (by omega) now) fun _ => 0
  rw [now] at one
  rw [byte_reply call₁] at run₂
  have now := (frozen_used run₂).trans one
  have fits := small (n + 1) _ (by omega) now
  have two := arena.take_used fits (longer u₂ n)
  have cached := arena.take_cached (C := writerAssert) usable.1 fits (longer u₂ n)
  rw [now] at two
  rw [grow_reply few call₂] at run₃
  have now := (frozen_used run₃).trans two
  have valid := cached_frozen run₃ cached
  rw [copy_reply call₃] at last
  have same := fun x low => copied call₃ few (x := x) low
  have final := (frozen_used last).trans ((same_used same).trans now)
  refine ⟨by omega, cached_frozen last (valid.same fun x mine => same x ?_)⟩
  have := records mine
  omega

/-- After the four allocations of NewEngine the runtime answers the three requests for the
push of a redeem script. -/
theorem push_runtime (used : arena.used m = 0) (few : n ≤ 75)
    (idle : ∀ x, alive x → Busy 0 x := by exact fun _ => busy_live) :
    PushRuntime permissions alive respond old fs r f m src n := fun vm pair main alt s via => by
  obtain ⟨⟨rfl, rfl, -, -⟩, count, -⟩ := stacks_place used via idle
  refine push_answers count (by decide) few (fun x mine => ?_) (by decide)
  have roots : ∀ x, roots alive (spot 0) (spot 55) x → Busy 6070 x := fun x mine => by
    have := busy_objects idle x mine
    exact ⟨by have := this.1; omega, this.2⟩
  have high (a : Word) (n : Nat) (low : 0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ a.toNat)
      (fits : a.toNat + n ≤ 2 ^ 64)
      (x : Word) (mine : ∃ i, i < n ∧ x = a + BitVec.ofNat 64 i) : Busy 6070 x := by
    have place : a.toNat ≤ x.toNat := by
      obtain ⟨i, lt, rfl⟩ := mine
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine ⟨.inr (low.trans place), fun mine => ?_⟩
    have := records mine
    omega
  rcases mine with (mine | mine) | mine
  · exact roots x mine
  · exact high _ _ (by decide) (by decide) x mine
  · exact high _ _ (by decide) (by decide) x mine

end BtcLean.Impl.ISA.X86.Model
