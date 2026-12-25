import BtcLean.Impl.ISA.X86.Arithmetic
import BtcLean.Impl.ISA.X86.LoopContracts
import BtcLean.Impl.ISA.X86.LoopObligations
import BtcLean.Impl.ISA.X86.LoopPrices

/-!
  # The arithmetic opcodes and the hash opcodes in the x86-64 script loop

  Checked claims:
  * With the image, the library and enough stack and heap, the 18 arithmetic and
    comparison opcodes without a VERIFY form do what the Script rule says.
  * The five hash opcodes do so too.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

variable {j : Job} {lib : Library} {f : Fees}

private theorem known (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (r : Runtime j.p lib j.H f) {base : Word} {code : Array (BitVec 8)}
    (mem : (base, code) ∈ loopTexts) : Arithmetic.Known j lib f.stack base code := fun _ _ given =>
  have h := image _ _ given.extra
  ⟨h.text mem, h.pop r, h.push r⟩

private theorem pays (P : Prices j f) {n : Nat} (le : n ≤ 3) : Arithmetic.Pays j f.stack n := by
  have := P.small 9 (by decide)
  have := P.deep
  have := Nat.mul_le_mul_right (j.H.charge 24) le
  exact ⟨by omega, by omega, by omega⟩

/-- The opcodes with numbers. -/
def numberSites : List (Nat × Word) :=
  [(139, 0x790ac0), (140, 0x790b60), (143, 0x790c00), (144, 0x790ca0), (145, 0x790d40),
    (146, 0x790e00), (147, 0x790ea0), (148, 0x790f60), (154, 0x791020), (155, 0x791100),
    (156, 0x7911e0), (158, 0x791360), (159, 0x791440), (160, 0x791520), (161, 0x791600),
    (162, 0x7916e0), (163, 0x7917c0), (164, 0x7918a0), (165, 0x791980)]

/-- Every opcode with numbers does what the Script rule says. -/
theorem numbers_plug (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (r : Runtime j.p lib j.H f) (P : Prices j f) (op : UInt8) (fn : Word)
    (site : (op.toNat, fn) ∈ numberSites) : Handles j lib fn opcodeArgs op := by
  have k {base : Word} {code : Array (BitVec 8)} := known (base := base) (code := code) image r
  have one := pays P (n := 1) (by decide)
  have two := pays P (n := 2) (by decide)
  have three := pays P (n := 3) (by decide)
  simp only [numberSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  rcases site with ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ |
    ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ |
    ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ |
    ⟨name, rfl⟩ | ⟨name, rfl⟩ <;> obtain rfl := byte_name name
  · exact Arithmetic.oneAdd_runs (k (by simp [loopTexts])) one
  · exact Arithmetic.oneSub_runs (k (by simp [loopTexts])) one
  · exact Arithmetic.negate_runs (k (by simp [loopTexts])) one
  · exact Arithmetic.abs_runs (k (by simp [loopTexts])) one
  · exact Arithmetic.not_runs (k (by simp [loopTexts])) one
  · exact Arithmetic.notEqual_runs (k (by simp [loopTexts])) one
  · exact Arithmetic.add_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.sub_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.boolAnd_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.boolOr_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.numEqual_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.numNotEqual_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.lessThan_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.greaterThan_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.lessThanOrEqual_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.greaterThanOrEqual_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.min_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.max_runs (k (by simp [loopTexts])) two
  · exact Arithmetic.within_runs (k (by simp [loopTexts])) three

private theorem digests (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (r : Runtime j.p lib j.H f) {type : Word × Array (BitVec 8)}
    {codes : List (Word × Array (BitVec 8))} (one : type ∈ loopTables)
    (all : ∀ t ∈ codes, t ∈ loopTexts ∨ t ∈ HashDriver.texts) :
    Digest.Known j lib f.stack type codes := fun _ _ given =>
  have h := image _ _ given.extra
  ⟨h.hashes r, h.tables _ one, fun t mem => (all t mem).elim h.text (h.signing.driver t)⟩

/-- The hash opcodes. -/
def hashSites : List (Nat × Word) :=
  [(166, 0x791a80), (167, 0x791c20), (168, 0x791e00), (169, 0x791fe0), (170, 0x792180)]

/-- Every hash opcode does what the Script rule says. -/
theorem hashes_plug (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (r : Runtime j.p lib j.H f) (P : Prices j f) (user : Canonical j.p) (op : UInt8) (fn : Word)
    (site : (op.toNat, fn) ∈ hashSites) : Handles j lib fn opcodeArgs op := by
  have makes := (r.signing (fun _ => False) fun _ => 0).makes
  have small := P.small 0 (by decide)
  have digest := P.digest
  have deep := P.deep
  simp only [hashSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  rcases site with ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ <;>
    obtain rfl := byte_name name
  · exact Digest.ripemd160_runs r.hashes makes (digests image r (by simp [loopTables])
      (by simp [loopTexts])) (by omega) (by omega) (by omega)
  · exact Digest.sha1_runs r.hashes makes (digests image r (by simp [loopTables])
      (by simp [loopTexts])) (by omega) (by omega) (by omega)
  · exact Digest.sha256_runs r.hashes r.sums (digests image r (by simp [loopTables])
      (by simp [loopTexts, HashDriver.texts])) (by omega) (by omega) (by omega)
  · exact Digest.hash160_runs r.hash160 makes (digests image r (by simp [loopTables])
      (by simp [loopTexts])) (by omega) (by omega) (by omega)
  · exact Digest.hash256_runs user r.hashes r.sums (digests image r (by simp [loopTables])
      (by simp [loopTexts, HashDriver.texts])) (by omega) (by omega) (by omega)

end BtcLean.Impl.ISA.X86.Loop
