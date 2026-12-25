import BtcLean.Impl.ISA.RV64.ParseAny
import BtcLean.Impl.ISA.RV64.WitnessStartChosen
import BtcLean.Impl.ISA.RV64.WitnessStartParse

/-!
  # The parser accepts or refuses the script on RV64

  Checked claims:
  * `chooses`: after the call of checkScriptParses the function goes on exactly if the
    script parses. Otherwise it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {q : ListSite} {J : Word → Prop} {script : List UInt8}
  {text : Word} {e depth fee turn copy cost size : Nat} {r : Nat → Word} {m : Memory}
  {post : State → Prop}

/-- The parser decides whether the function goes on. -/
theorem chooses (H : Asked A lib e depth fee turn copy) (which : q = keySite ∨ q = hashSite)
    (P : Phase A.G J A.f A.d 384 32 A.own A.own A.G.start cost (A.chosen q script text size) m)
    (ret : r 1 = verify + word q.parsed) (stack : r 2 = A.f) (thread : r 27 = A.G.g)
    (args : r 10 = 0 ∧ r 11 = text ∧ r 12 = word script.length ∧ r 13 = word size)
    (bytes : Span (Seen A.G.p fun x => A.G.I x ∨ J x) text script.length ∧
      ∀ i (h : i < script.length), m (text + word i) = script[i].toBitVec)
    (fits : script.length ≤ size ∧ size < 2 ^ 63) (short : script.length ≤ 10000)
    (rich : cost + turn ≤ A.G.H.room A.G.start)
    (good : ∀ u, Spend.Parses script → Chosen A q J (cost + turn) script text size u →
      Served A.G.p lib post u)
    (bad : ∀ u, ¬Spend.Parses script → Leaving A.G A.f A.own (cost + turn) A.link u →
      u.regs 10 ≠ 0 → Served A.G.p lib post u) :
    Served A.G.p lib post ⟨btcdRV64CheckScriptParsesBase, r, m⟩ := by
  obtain ⟨a10, a11, a12, a13⟩ := args
  have code := H.code J m P.same
  have b := P.body (qs := []) nofun
  have whole : (word size).toNat = size := by
    rw [word, BitVec.toNat_ofNat]
    omega
  refine ScriptHash.parsesRun (G := A.G.later J m) code.redeem.parse b.stage.frame H.deep.1
    (by dsimp only; decide) (code.redeem.tables bytes.1) ret
    (by rcases which with rfl | rfl <;> decide) stack thread a10 a11 a12 a13
    (bytes.1.mono fun _ s => s.2) bytes.2 (by omega) (by omega) (by omega) H.turns (P.room rich)
    fun u pc sp g nil spent => ?_
  have c := b.step (o := 8) (n := 16) (rs := []) spent
    (by rcases which with rfl | rfl <;> rfl) (by decide) (by decide)
  rw [Nat.zero_add] at c
  have Q := P.close (K := fun _ => False) (mine := []) c (by decide) nofun
    nofun nofun nofun .nil (fun _ _ _ _ => nofun)
  have keep := Phase.kept (K := fun _ => False) c
  simp only [or_false, List.nil_append] at Q keep
  by_cases valid : Spend.Parses script
  · exact good u valid ⟨⟨pc, sp, g, Q⟩, fun _ => nil.mpr valid,
      ⟨bytes.1.mono fun x s => ⟨s.1, (keep x s.2).1⟩,
        fun i lt => ((keep _ (bytes.1.2 i lt).2).2).trans (bytes.2 i lt)⟩, fits, by omega⟩
  have err : u.regs 10 ≠ 0 := fun zero => valid (nil.mp zero)
  have code2 := H.code J u.mem Q.same
  have low := c.low
  have home := Q.words (0, A.link) (List.mem_append_left _ (.head _))
  dsimp only at home
  rw [show A.f + word 0 = A.f from BitVec.add_zero _] at home
  obtain ⟨pc', r', m'⟩ := u
  dsimp only at pc sp g err code2 low home Q
  subst pc
  refine .block (unparsed which code2.self.1 code2.self.2.2 sp err home H.even low.1 low.2.2)
    fun v ⟨pc, sp2, g2, some_, mem⟩ => bad v valid ⟨pc, sp2, g2.trans g, ?_⟩ some_
  rw [mem]
  exact Q.spent

end BtcLean.Impl.ISA.RV64.WitnessStart
