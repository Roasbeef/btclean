import BtcLean.Impl.ISA.RV64.CoreLaxFirst
import BtcLean.Impl.ISA.RV64.CoreLaxSecond
import BtcLean.Impl.ISA.X86.EvalPubKeyLaxContents

/-!
  # All headers of the lax DER parser on RV64

  Checked claims:
  * The parser fails exactly if the reference parser does.
  * Otherwise it knows the position and the length of both integers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open X86.Eval.PubKey (sequenceBytes laxContents parseLax_eq_contents)

variable {p : Permissions} {m : Memory} {r : Nat → Word} {data : Word} {body : List UInt8}

/-- The parser reads the headers from the first call on. -/
theorem laxHeaders (linked : Linked p m) (bytes : SigBytes p m data body)
    (bound : body.length < 2 ^ 31) (total : r 8 = word body.length) (src : r 9 = data) :
    CheckedArrives p ⟨laxRule + 82, r, m⟩ (fun t =>
      (Der.parseLax body = none ∧ LaxBad r m t) ∨
      ∃ s n i k, s + n ≤ body.length ∧ i + k ≤ body.length ∧
        Der.parseLax body = some (Der.laxValues ((body.drop s).take n) ((body.drop i).take k)) ∧
        t.pc = laxRule + 294 ∧ t.regs 15 = word s ∧ t.regs 12 = word n ∧ t.regs 22 = word i ∧
        t.regs 23 = word k ∧ LaxKept r t.regs ∧ t.mem = m) := by
  have rule := parseLax_eq_contents body
  rw [laxContents] at rule
  obtain ⟨t1, path1, ⟨none, bad⟩ | ⟨q, fit, some, pc, pos, len, kept, mem⟩⟩ :=
    laxSequence linked bytes bound total src
  · rw [none] at rule
    exact ⟨t1, path1, .inl ⟨rule, bad⟩⟩
  rw [some] at rule
  obtain ⟨pc1, r1, m1⟩ := t1
  dsimp only at *
  subst pc mem
  obtain ⟨t2, path2, ⟨none, bad⟩ | ⟨s, n, fit1, some, pc, pos1, count1, next, len, kept2, mem⟩⟩ :=
    laxFirst linked bytes bound len ((kept 9 (by simp)).trans src) pos fit
  · simp only [Option.bind_eq_bind, Option.bind_some, none, Option.bind_none, Option.map_none]
      at rule
    exact ⟨t2, path1.trans path2, .inl ⟨rule, bad.1, bad.2.1, kept.trans bad.2.2.1, bad.2.2.2⟩⟩
  have kept2 := kept.trans kept2
  obtain ⟨pc1, r2, m2⟩ := t2
  dsimp only at *
  subst pc mem
  obtain ⟨t3, path3, ⟨none, bad⟩ | ⟨i, k, fit2, some2, pc, pos2, count2, a, b, kept3, mem⟩⟩ :=
    laxSecond linked bytes bound len ((kept2 9 (by simp)).trans src) next fit1
  · simp only [Option.bind_eq_bind, Option.bind_some, some, none, Option.bind_none,
      Option.map_none] at rule
    exact ⟨t3, (path1.trans path2).trans path3,
      .inl ⟨rule, bad.1, bad.2.1, kept2.trans bad.2.2.1, bad.2.2.2⟩⟩
  · simp only [Option.bind_eq_bind, Option.bind_some, some, some2, Option.map_some,
      Option.pure_def] at rule
    exact ⟨t3, (path1.trans path2).trans path3, .inr ⟨s, n, i, k, fit1, fit2, rule, pc,
      b.trans pos1, a.trans count1, pos2, count2, kept2.trans kept3, mem⟩⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
