import BtcLean.Impl.ISA.RV64.BufferFrame
import BtcLean.Impl.ISA.RV64.ExecuteRipemdBytes

/-!
  # The byte loops of btcd's signature cache on RV64

  The method checkSignature of the signature cache clears a local array of 32
  bytes and copies it twice to the arguments of a call. One of the copies uses
  registers that no other linked function uses for this loop.

  Checked claims:
  * This loop copies a word in each round, like the other copy loops.
  * A zero loop on the frame gives four known words.
-/

namespace BtcLean.Impl.ISA.RV64.ByteLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.RV64.Buffer (Stage)
open BtcLean.Impl.ISA.RV64.Execute (transferByte)
open BtcLean.Impl.ISA.RV64.Method (Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot (quad)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The loop with its source in register 7 and its destination in register 8. -/
def fromHash : Array (BitVec 8) := #[
    0x83#8, 0x82#8, 0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x54#8, 0x00#8, 0x83#8, 0x82#8, 0x13#8,
    0x00#8, 0xa3#8, 0x00#8, 0x54#8, 0x00#8, 0x83#8, 0x82#8, 0x23#8, 0x00#8, 0x23#8, 0x01#8,
    0x54#8, 0x00#8, 0x83#8, 0x82#8, 0x33#8, 0x00#8, 0xa3#8, 0x01#8, 0x54#8, 0x00#8, 0x83#8,
    0x82#8, 0x43#8, 0x00#8, 0x23#8, 0x02#8, 0x54#8, 0x00#8, 0x83#8, 0x82#8, 0x53#8, 0x00#8,
    0xa3#8, 0x02#8, 0x54#8, 0x00#8, 0x83#8, 0x82#8, 0x63#8, 0x00#8, 0x23#8, 0x03#8, 0x54#8,
    0x00#8, 0x83#8, 0x82#8, 0x73#8, 0x00#8, 0xa3#8, 0x03#8, 0x54#8, 0x00#8, 0xa1#8, 0x03#8,
    0x21#8, 0x04#8, 0xe3#8, 0x1e#8, 0x73#8, 0xfa#8]

variable {p : Permissions} {b src dst : Word} {m heap : Memory}

/-- Eight copied bytes are a copied word. -/
theorem _root_.BtcLean.Impl.ISA.Core.Copy.Prefix.store (copied : Prefix m heap src dst 8 8) :
    heap = storeLE 8 m dst (readLE m src 8) := by
  funext x
  unfold storeLE
  by_cases inside : (x - dst).toNat < 8
  · rw [ite_eq_left inside]
    have at_ : x = dst + word (x - dst).toNat := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have same := copied.2 _ inside
    rw [← at_] at same
    rw [same]
    generalize (x - dst).toNat = k at inside
    simp only [readLE, word]
    interval_cases k <;> bv_decide
  rw [ite_eq_right inside]
  have one := copied.1 x 1 fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    omega
  have low (q : Memory) : (readLE q x 1).truncate 8 = q x := by simp [readLE]
  rw [← low heap, one, low]

/-- A round from register 7 to register 8. -/
theorem roundHash (ex : TextAccess p b fromHash.size) : Round p b fromHash 7 8 := by
  intro r m text apart read write
  have safe := codeAway write ex.2
  have initial : Prefix m m (r 7) (r 8) 8 0 := Core.Copy.start
  have start : b = b + BitVec.ofNat 64 0 := (BitVec.add_zero b).symm
  rw [show (⟨b, r, m⟩ : State) = ⟨b + BitVec.ofNat 64 0, r, m⟩ by rw [← start]]
  rv_window text ex
  rw [← BitVec.add_zero (r 7), ← BitVec.add_zero (r 8)]
  apply transferByte text safe read write apart initial (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 7
    rv_window image ex
    apply transferByte text safe read write apart copied (by decide) (by decide)
    intro mem image copied
  rv_window image ex
  refine ⟨_, .refl, ?_, rfl, rfl, fun k a b c => by simp [put_apply, a, b, c], copied.store⟩
  simp [eq_comm (a := r 6)]

end BtcLean.Impl.ISA.RV64.ByteLoop

namespace BtcLean.Impl.ISA.RV64.Buffer.Stage

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot (quad)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)} {sp g here : Word}
  {depth cost off : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {r : Nat → Word}

/-- A zero loop clears 32 bytes of the frame. -/
theorem wipe (b : Stage p H L rs sp g depth I start first l cost m)
    (code : Linked p I start (here, ByteLoop.zeros)) (dest : r 5 = sp + word off)
    (stop : r 6 = sp + word off + 32) (stack : r 2 = sp) (thread : r 27 = g)
    (avoid : Avoid l [(off, 32)] L.top) (fits : L.Fits off 32) :
    CheckedArrives p ⟨here, r, m⟩ fun u => Runs (here + 38) sp g u ∧
      (∀ k, k ≠ 5 → u.regs k = r k) ∧
      Stage p H L rs sp g depth I start first (quad off (fun _ => 0) ++ l) cost u.mem := by
  obtain ⟨u, path, pc, keep, mem⟩ := ByteLoop.zero (r := r) (m := m) code.1
    (code.now b.kept.frame) (by rw [stop, dest])
    (by rw [dest]; exact b.kept.frame.held.high b.kept.frame.held.write fits.inside)
  refine ⟨u, path, ⟨pc, (keep 2 (by decide)).trans stack, (keep 27 (by decide)).trans thread⟩,
    keep, ?_⟩
  rw [mem, dest]
  exact b.fill avoid fits

end BtcLean.Impl.ISA.RV64.Buffer.Stage
