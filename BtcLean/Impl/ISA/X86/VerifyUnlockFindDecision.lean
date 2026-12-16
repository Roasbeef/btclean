import BtcLean.Impl.ISA.X86.VerifyUnlockFindReady

/-!
  # The linked pattern decision at the P2PKH cursors

  The measured comparison coincides with the independent byte test
  at token starts. Offset 25 is the exhausted range. After the only
  possible full match the cursor moves from offset two to offset 23.

  Checked claims:
  * A miss preserves the cursor and the deletion count.
  * An equal signature at offset two removes exactly the hash push.
  * Both results preserve the retained script and the caller reads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Testing the nonempty pattern at a token start or at the end of
the script increments the deletion count precisely for an equal
signature at offset two. It otherwise keeps both inputs. -/
theorem FindTest.decideAt
    (test : FindTest hash signature buffer r (lockAt i) bytes deleted s)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (start : i ∈ [0, 1, 2, 23, 24] ∨ i = 25)
    (prior : i = 2 → deleted = 0) (room : bytes.length ≤ 25) :
    ∃ t, CheckedTrace permissions s t ∧ FindReads s.mem t.mem ∧
      (if i = 2 ∧ signature = hash then FindReady hash signature buffer r 23 bytes 1 t
       else FindReady hash signature buffer r i bytes deleted t) := by
  have limit : i ≤ 25 := by simp at start; omega
  let n := (Script.pushEncoding signature).length
  obtain ⟨u, path, pc, mem, tls, slots, regs⟩ := test.room size limit (n := n) rfl
  have actual : FindObjects hash signature buffer u.mem := mem ▸ test.inputs
  by_cases short : 25 - i < n
  · have skip : ¬(i = 2 ∧ signature = hash) := by
      rintro ⟨rfl, same⟩
      dsimp [n] at short
      rw [Spend.signaturePush_length bound, same, size] at short
      exact (by decide : ¬25 - 2 < (if 20 ≤ 75 then 1 else if 20 ≤ 255 then 2 else 3) + 20)
        short
    rw [ite_eq_left short] at pc
    have reads : FindReads s.mem u.mem := by rw [mem]; exact fun _ _ _ _ => rfl
    refine ⟨u, path, reads, ?_⟩
    rw [ite_eq_right skip]
    exact test.ready size path pc tls reads slots (mem ▸ test.locals)
  rw [ite_eq_right short] at pc
  have live : i ∈ [0, 1, 2, 23, 24] := start.resolve_right (by
    have pos : 0 < n := test.inputs.size.1
    omega)
  obtain ⟨width, tag, hi⟩ := regs (by omega)
  obtain ⟨v, scan, site, spill, base, kept, direct, count⟩ :=
    slots.compare (n := n) pc actual size rfl (by omega) width hi
  have eqv : Script.pushEncoding signature = lockSlice hash i n ↔
      i = 2 ∧ signature = hash := eq_comm.trans (Spend.keyHashCursor_take size bound live)
  simp only [eqv] at site
  rw [mem] at spill
  have reads : FindReads s.mem v.mem := by rw [spill]; exact FindReads.spill _ _
  have locals : FindLocals v.mem (lockAt i) bytes := by
    rw [spill]
    exact test.locals.spillSize room _
  by_cases same : i = 2 ∧ signature = hash
  · rw [ite_eq_left same] at site
    have encoded : n = 21 := by
      dsimp [n]
      rw [Spend.signaturePush_length bound, same.2, size]
      rfl
    rw [same.1, prior same.1] at kept
    have input := reads.inputs test.inputs size
    rw [encoded] at count tag spill
    obtain ⟨t, hit, next, fs, advanced, afterHit⟩ :=
      kept.consume site input size (by rw [spill]; exact Scan.read_eight _ _ _)
        (direct.trans tag) count
    have full : FindReads s.mem t.mem := by
      rw [advanced]
      exact reads.trans (FindReads.advance _ _)
    refine ⟨t, (path.trans scan).trans hit, full, ?_⟩
    rw [ite_eq_left same]
    exact test.ready size ((path.trans scan).trans hit) next
      (fs.trans (base.trans tls)) full afterHit (by rw [advanced]; exact locals.advance room _)
  rw [ite_eq_right same] at site
  refine ⟨v, path.trans scan, reads, ?_⟩
  rw [ite_eq_right same]
  exact test.ready size (path.trans scan) site (base.trans tls) reads kept locals

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
