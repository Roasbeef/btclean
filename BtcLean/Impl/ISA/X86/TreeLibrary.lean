import BtcLean.Impl.ISA.X86.TaprootLibrary
import BtcLean.Impl.ISA.X86.TreeCalls

/-!
  # The library also serves a Taproot script path on x86-64

  The proof about the commitment of a script path assumes contracts for the
  tagged hash with three tags, for an empty slice, for the order of two hashes,
  for the tweak of a key and for the comparison of two errors.

  Checked claims:
  * The library that meets all contracts of the script loop also meets these
    contracts.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (TapTag tweaked)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (bytesOfNat_length)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start : Memory}
  {s : State} {depth top fee most : Nat} {base a b c : Word} {code : Array (BitVec 8)}

private theorem back (e : GoEnter p A.heap depth top base code I start s) {m : Memory} :
    Back s (ret s a b c m) := ⟨rfl, rfl, rfl, e.run.low, e.run.high⟩

/-- The library knows each tag by the address of its text. -/
private theorem tag_name (k : TapTag) : tagName k.x86.2.1 = k.name := by
  cases k <;> decide

private theorem low_bit {x : Bool} : bit x &&& 0xff = if x then 1 else 0 := by cases x <;> rfl

private theorem positive {x : Bool} : 0 < (bit (!x)).toInt ↔ x = false := by cases x <;> decide

/-- A tweaked key has 32 bytes. -/
private theorem tweaked_length {key hash out : List UInt8} {odd : Bool}
    (h : tweaked key hash = some (odd, out)) : out.length = 32 := by
  unfold tweaked at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    cases h
    exact bytesOfNat_length _ _
  · cases h

/-- The reply with a tweaked key. -/
private theorem tweak_spec {key hash : List UInt8}
    (e : GoEnter p A.heap depth 96 base code I start s) :
    Back s (tweakAt s (tweaked key hash)) ∧
      TweakReply 40 (tweaked key hash) (s.regs 4) (tweakAt s (tweaked key hash)) ∧
      GoEffect p writerAssert A.heap (s.regs 4) [(s.regs 4 + 8, 88)] fee s.mem
        (tweakAt s (tweaked key hash)).mem := by
  cases eq : tweaked key hash with
  | none =>
    exact ⟨back e, ⟨fun _ => by change (1 : Word) ≠ 0; decide, nofun⟩,
      GoEffect.refl.weaken (Nat.zero_le _)⟩
  | some pair =>
    obtain ⟨odd, out⟩ := pair
    have size := tweaked_length eq
    refine ⟨back e, ⟨nofun, fun _ _ same => ?_⟩, ?_⟩
    · cases same
      refine ⟨rfl, low_bit, ShaReply.reads (by rw [size]; rfl) (by omega) fun i lt => ?_⟩
      exact (writeList_byte (by omega) lt).trans
        (congrArg UInt8.toBitVec (List.getD_eq_getElem _ _ lt))
    refine ((GoEffect.changes (writeList_changes (a := s.regs 4 + word 40) (bytes := out))
      fun x mine r one => ?_).mono fun r one => ?_).weaken (Nat.zero_le _)
    · obtain rfl := List.mem_singleton.mp one
      exact e.frame.held.off_high (off := 40) (e.frame.held.records x mine)
        (by dsimp only; omega)
    · obtain rfl := List.mem_singleton.mp one
      exact ⟨_, .head _, 32, by dsimp only; rw [BitVec.add_assoc]; rfl, by dsimp only; omega⟩

/-- The library serves the calls of the commitment check. -/
theorem tree_services (u : Usable p A) (bound : most < 2 ^ 62) (enough : 32 ≤ fee)
    (type : Span p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size) :
    TreeCalls p (loopLibrary A) A.heap depth most fee where
  tagged k I start input s e tag _ _ _ _ _ _ _ size _ _ actual _ room := by
    have text : holding s.mem (s.regs 7) = input := by rw [holding, size, actual]
    obtain ⟨-, read, write, free, live, digest, effect⟩ := digest_spec (s := s) (sp := s.regs 4)
      (rs := [(s.regs 4 + 8, 48)]) u (Secp256k1.taggedHash_length k.name input)
      (enough.trans room)
    refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
      (t := digestAt A s _) ?_ ⟨back e, read, write, free, live, digest, effect.weaken enough⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, text, tag, tag_name]
    iterate 6 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  make I start n s e at_ image zero cap few room := by
    have services := ((loop_services u depth).signing (fun _ => False) fun _ => 0).slices
    obtain ⟨ready, some', all⟩ := services .byte 0 n I start s e at_ image type zero cap
      (Nat.zero_le _) (by omega) (by simpa [GoElement.width] using room)
    refine ⟨ready, some', fun t reply => ?_⟩
    obtain ⟨back, ⟨fresh, -, -⟩, effect⟩ := all t reply
    rw [show GoElement.byte.width * n = n from Nat.one_mul n] at fresh effect
    exact ⟨back, fresh.1, fresh.2, fresh.3, fresh.4, effect⟩
  compare I start a b s e one two _ _ := by
    refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
      (t := ret s (bit (!Script.Taproot.bytesLe a b)) 0 0 s.mem) ?_
      ⟨back e, positive, .refl⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, one.bytes, two.bytes]
    iterate 11 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  tweak I start key hash s e slice actual _ _ _ := by
    refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
      (t := tweakAt s (tweaked key hash)) ?_ (tweak_spec e)
    unfold taprootReply
    dsimp only
    rw [e.run.pc, slice.bytes, actual]
    iterate 13 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  errors I start s e _ _ := by
    refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
      (t := ret s (bit (s.regs 3 = s.regs 1)) 0 0 s.mem) ?_ ⟨back e, ?_, .refl⟩
    · unfold taprootReply
      dsimp only
      rw [e.run.pc]
      iterate 12 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl]
    · refine low_bit.trans ?_
      simp only [decide_eq_true_eq]

end BtcLean.Impl.ISA.X86.Services
