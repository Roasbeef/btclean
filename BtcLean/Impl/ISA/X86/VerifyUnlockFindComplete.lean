import BtcLean.Impl.ISA.X86.VerifyUnlockFindWalk

/-!
  # The temporary script after all P2PKH comparisons

  Unmatched reads preserve the prefix up to the cursor. A match at
  offset two joins the first two opcodes to the final two. Both paths
  end at the same count test with the independent deletion result.

  Checked claims:
  * The temporary script has exactly the independently specified bytes.
  * The live deletion count is the number of original matching tokens.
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

open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

private theorem appendPrefix (walk : FindWalk hash signature buffer r i
    ((payToPubKeyHashScript hash).take i) 0 s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (live : i ∈ [0, 1, 2, 23, 24]) (miss : ¬(i = 2 ∧ signature = hash))
    (width : n = if i = 2 then 21 else 1) (input : i + n ≤ 25) :
    ∃ u, FindWalk hash signature buffer r (i + n)
      ((payToPubKeyHashScript hash).take (i + n)) 0 s u := by
  rw [List.take_add]
  exact walk.keep size bound live (fun _ => rfl) miss width input
    (by rw [List.length_take]; omega)

/-- If the signature differs from the commitment the scan keeps
every original byte and records no deletions. -/
theorem FindWalk.unchanged (walk : FindWalk hash signature buffer r 2
    ((payToPubKeyHashScript hash).take 2) 0 s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (ne : signature ≠ hash) :
    ∃ u, FindWalk hash signature buffer r 25 (payToPubKeyHashScript hash) 0 s u := by
  obtain ⟨_, a⟩ := appendPrefix (n := 21) walk size bound (by simp) (by simp [ne]) rfl
    (by decide)
  obtain ⟨_, b⟩ := appendPrefix (n := 1) a size bound (by simp) (by simp) rfl (by decide)
  obtain ⟨u, c⟩ := appendPrefix (n := 1) b size bound (by simp) (by simp) rfl (by decide)
  rw [List.take_of_length_le (Spend.keyHashLength size).le] at c
  exact ⟨u, c⟩

/-- A matching signature removes the direct hash push and joins the
two leading opcodes to the two trailing opcodes in the temporary. -/
theorem FindWalk.shortened (walk : FindWalk hash hash buffer r 2
    ((payToPubKeyHashScript hash).take 2) 0 s t) (size : hash.length = 20) :
    ∃ u, FindWalk hash hash buffer r 25
      ((payToPubKeyHashScript hash).take 2 ++ (payToPubKeyHashScript hash).drop 23) 1 s u := by
  obtain ⟨_, a⟩ := walk.remove size (by rw [List.length_take]; omega)
  have op : lockSlice hash 23 1 = [136] := by rw [lockSlice, Spend.keyHashTail size]; rfl
  rw [op] at a
  obtain ⟨u, b⟩ := a.keep (n := 1) size (by omega) (by simp) (by simp) (by simp)
    rfl (by decide) (by simp only [List.length_append, List.length_take, List.length_cons,
      List.length_nil]; omega)
  have last : lockSlice hash 24 1 = [172] := by
    rw [lockSlice, show 24 = 23 + 1 from rfl, ← List.drop_drop, Spend.keyHashTail size]
    rfl
  rw [last, List.append_assoc] at b
  rw [Spend.keyHashTail size]
  exact ⟨u, b⟩

/-- The linked scan computes the independently deleted bytes and
number of full-token matches before the count branch at +895. -/
theorem FindWalk.complete (walk : FindWalk hash signature buffer r 0 [] 0 s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ u, FindSteps s u ∧ FindReads s.mem u.mem ∧ FindRead hash signature buffer r 25 0
      (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature))
      (Spend.keyHashMatches hash signature).length false u := by
  obtain ⟨_, a⟩ := appendPrefix (i := 0) (n := 1) walk size bound (by simp) (by simp)
    rfl (by decide)
  obtain ⟨_, b⟩ := appendPrefix (n := 1) a size bound (by simp) (by simp) rfl (by decide)
  rw [Spend.keyHashDeletion_bytes size, (Spend.keyHashDeletion_count size bound).1]
  by_cases same : signature = hash
  · subst signature
    rw [ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨_, hit⟩ := b.shortened size
    exact hit.finish size bound
      (by rw [List.length_append, List.length_take, List.length_drop,
        Spend.keyHashLength size]; decide)
  rw [ite_eq_right same, ite_eq_right same]
  obtain ⟨_, miss⟩ := b.unchanged size bound same
  exact miss.finish size bound (Spend.keyHashLength size).le

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
