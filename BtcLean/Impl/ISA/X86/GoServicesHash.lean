import BtcLean.Impl.ISA.X86.GoServicesCalls
import BtcLean.Impl.ISA.X86.PayToHashCalls

/-!
  # One library meets the contracts of a P2SH spend on x86-64

  Outside the signature check, a P2SH spend uses seven library contracts. The
  library of simple functions that serves btcd's CHECKSIG also meets these
  seven. So the theorems about P2SH do not assume contradictory contracts.

  Checked claims:
  * The runtime appends to the list of scripts and joins strings as the
    contracts say.
  * HASH160 writes its digest to the argument area of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start m : Memory}
  {s : State} {depth top fee : Nat} {base a b c : Word} {code : Array (BitVec 8)}
  {result : State → Prop}

private theorem answer {t : State} (eq : next A s = t) (h : result t) :
    Answers (library A) s result := ⟨trivial, ⟨_, rfl⟩, fun _ same => by rwa [same, eq]⟩

private theorem back (e : GoEnter p A.heap depth top base code I start s) :
    Back s (ret s a b c m) := ⟨rfl, rfl, rfl, e.run.low, e.run.high⟩

private theorem grows (u : Usable p A) : PayToHash.Grows p (library A) A.heap depth := by
  intro I start s e size old _ type _ _ _ room
  have spec := A.take_spec (C := writerAssert) (p := p) (m := s.mem) (n := 96)
    (sp := s.regs 4) (rs := [(s.regs 4 + 8, 40)]) u.1 u.2 room fun i => s.mem (s.regs 0 + word i)
  obtain ⟨lined, read, write, free, live, bytes, effect⟩ := spec
  refine answer (t := ret s (A.top s.mem) 3 4
    (A.take s.mem 96 fun i => s.mem (s.regs 0 + word i))) ?_
    ⟨back e, rfl, rfl, ⟨read, write, free, live⟩, lined, fun i lt => bytes i (by omega), effect⟩
  unfold next
  dsimp only
  rw [e.run.pc]
  iterate 13 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, type, ite_eq_right (by decide), size, old]
  rfl

private theorem concats (u : Usable p A) : PayToHash.Concats p (library A) A.heap depth := by
  intro I start s e _ _ _ room
  have spec := A.take_spec (C := writerAssert) (p := p) (m := s.mem)
    (n := (s.regs 1).toNat + (s.regs 6).toNat) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 40)])
    u.1 u.2 room fun i => if i < (s.regs 1).toNat then s.mem (s.regs 3 + word i)
      else s.mem (s.regs 7 + word (i - (s.regs 1).toNat))
  refine answer (t := ret s (A.top s.mem) (word ((s.regs 1).toNat + (s.regs 6).toNat))
    (word ((s.regs 1).toNat + (s.regs 6).toNat))
      (A.take s.mem ((s.regs 1).toNat + (s.regs 6).toNat) fun i =>
        if i < (s.regs 1).toNat then s.mem (s.regs 3 + word i)
        else s.mem (s.regs 7 + word (i - (s.regs 1).toNat)))) ?_ ⟨back e, spec.2.2.2.2.2.2⟩
  unfold next
  dsimp only
  rw [e.run.pc]
  iterate 14 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

private theorem laid (m : Memory) (a : Word) (bytes : List UInt8) {i : Nat}
    (lt : i < bytes.length) (small : bytes.length < 2 ^ 64) :
    lay m a bytes (a + word i) = (bytes.getD i 0).toBitVec := by
  have off : (a + word i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  rw [lay, off, ite_eq_left lt]

private theorem hashes : PayToHash.Hashes160 p (library A) A.heap depth fee := by
  intro I start s bytes e size _ _ source stored _
  have length := BtcLean.Hash160.hash160_length bytes
  have actual : ShaReply.argument s.mem (s.regs 0) (s.regs 3) = bytes :=
    ShaReply.reads size (by have := source.1.1; omega) stored
  refine answer (t := ret s 0 0 0 (lay s.mem (s.regs 4 + 8) (BtcLean.Hash160.hash160 bytes))) ?_
    ⟨back e, fun i lt => laid _ _ _ (by omega) (by omega), ?_⟩
  · unfold next
    dsimp only
    rw [e.run.pc]
    iterate 15 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, actual]
  have change : Changes [(s.regs 4 + 8, 48)] s.mem
      (lay s.mem (s.regs 4 + 8) (BtcLean.Hash160.hash160 bytes)) := fun x gap => by
    have := gap _ (.head _)
    dsimp only at this
    exact ite_eq_right (by omega)
  exact (GoEffect.changes change fun x mine r one => by
    obtain rfl := List.mem_singleton.mp one
    exact e.frame.held.off_high (off := 8) (e.frame.held.records x mine)
      (show 8 + 48 ≤ 56 by decide)).weaken
      (Nat.zero_le _)

/-- One library meets all contracts of a P2SH spend outside the signature
check. -/
theorem spends (u : Usable p A) : PayToHash.Calls p (library A) A.heap depth fee where
  makes := (calls (I := fun _ => True) (start := fun _ => 0) (checkFee := 0) (askFee := 0)
    (fee := 0) u le_rfl).makes
  slices := (calls (I := fun _ => True) (start := fun _ => 0) (checkFee := 0) (askFee := 0)
    (fee := 0) u le_rfl).slices
  compares := (calls (I := fun _ => True) (start := fun _ => 0) (checkFee := 0) (askFee := 0)
    (depth := 0) (fee := 0) u le_rfl).compares
  boxes := (calls (I := fun _ => True) (start := fun _ => 0) (checkFee := 0) (askFee := 0)
    (fee := 0) u le_rfl).boxes
  concats := concats u
  grows := grows u
  hashes := hashes

end BtcLean.Impl.ISA.X86.Services
