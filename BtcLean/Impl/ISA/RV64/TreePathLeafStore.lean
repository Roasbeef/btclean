import BtcLean.Impl.ISA.HandlerPhase
import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.TreePathLeafBlocks

/-!
  # verifyWitnessProgram stores the leaf hash on RV64

  Checked claims:
  * `leafStored`: the function hashes the script as a tapscript leaf. The BIP341
    leaf hash is then in the 32 bytes at offset 28 of the Taproot data, and all
    inputs keep their values.
  * `leafAdded`: the same step from the state at its start.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Taproot (Hashed TreeTools leafRun)
open BtcLean.Impl.ISA.RV64.WitnessStart (verify)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (leafCost)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (tapLeafHash)

variable {G : Ground} {lib : Library} {J : Word → Prop} {f o text : Word}
  {d e fee most cost size : Nat} {rs own : List (Word × Nat)} {l : List (Nat × Word)}
  {first : Memory} {s : State} {script : List UInt8} {post : State → Prop}

/-- The place of the leaf hash in the Taproot data. -/
abbrev leafSlot (o : Word) : Word × Nat := (o + word 28, 32)

/-- A byte of a reply in memory. -/
private theorem reply_byte {m : Memory} {b len : Word} {i : Nat} (lt : i < len.toNat) :
    ((ShaReply.argument m b len).getD i 0).toBitVec = m (b + word i) := by
  have small : i < (ShaReply.argument m b len).length := by
    rw [ShaReply.argument, List.length_ofFn]
    exact lt
  rw [List.getD_eq_getElem _ _ small]
  simp only [ShaReply.argument, List.getElem_ofFn, word]

/-- The function stores the leaf hash of the script. -/
theorem leafStored
    (P : Phase G J f d 384 32 rs (leafSlot o :: own) first cost l s.mem)
    (pc : s.pc = verify + word 2540) (stack : s.regs 2 = f) (thread : s.regs 27 = G.g)
    (code : Linked G.p (fun x => G.I x ∨ J x) s.mem (verify, btcdRV64VerifyWitnessProgram))
    (tools : TreeTools G.p lib G.H (fun x => G.I x ∨ J x) s.mem e fee most)
    (cached : writerAssert.Cached G.p G.H s.mem) (deep : 8 ≤ e ∧ e + 120 ≤ d)
    (known : (224, text) ∈ l ∧ (152, word script.length) ∈ l ∧ (168, word size) ∈ l ∧
      (392, G.vm) ∈ l)
    (avoid : Avoids l 8 64 432 = true ∧ Avoids l 304 32 432 = true)
    (held : readLE s.mem (G.vm + 424) 8 = o)
    (field : Span (fun x => G.I x ∨ J x) (G.vm + 424) 8) (object : Span G.p.readable o 1)
    (bytes : Span (Seen G.p fun x => G.I x ∨ J x) text script.length ∧
      ∀ i (h : i < script.length), s.mem (text + word i) = script[i].toBitVec)
    (fits : script.length ≤ size ∧ size < 2 ^ 63)
    (short : (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (room : leafCost G.H fee ≤ G.H.room s.mem)
    (next : ∀ u, u.pc = verify + word 2728 → u.regs 2 = f → u.regs 27 = G.g →
      Phase G (fun x => J x ∨ ∃ r ∈ [leafSlot o], Hits r x) f d 384 32 rs own first
        (cost + leafCost G.H fee) l u.mem →
      (∀ x, G.I x ∨ J x → u.mem x = s.mem x) →
      (∀ i < 32, u.mem (o + word 28 + word i) = ((tapLeafHash 0xc0 script).getD i 0).toBitVec) →
      Served G.p lib post u) :
    Served G.p lib post s := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at P pc stack thread code tools cached held bytes room next
  subst pc
  have fr := P.stage.frame
  have b := P.body (qs := []) nofun
  have ask := leafAsk code.1 code.2.2 stack b.low.1 b.low.2.2 (P.words (224, text) known.1)
    (P.words (152, word script.length) known.2.1) (P.words (168, word size) known.2.2.1)
  refine .block ask ?_
  rintro ⟨pc1, r1, m1⟩ ⟨pc, ret, sp, g, a0, a1, a2, a3, mem⟩
  dsimp only at pc ret sp g a0 a1 a2 a3 mem
  subst mem
  have whole : (word size).toNat = size := by
    rw [word, BitVec.toNat_ofNat]
    omega
  -- The hash of the script.
  have area : GoFrame G.p G.H ⟨r1 2, d, 72⟩ (r1 27) (fun x => G.I x ∨ J x) m1 m1 := by
    rw [sp, g, thread]
    exact (fr.enter (d := d) (top := 72) (Nat.le_refl _) (by dsimp only; decide)).rebase
  have even : r1 1 &&& ~~~1 = r1 1 := by
    rw [ret]
    decide
  have kind : UInt8.ofBitVec ((r1 10).truncate 8) = 0xc0 := by
    rw [a0]
    decide
  have arg : SliceArg G.p G.H ⟨r1 2, d, 72⟩ m1 (r1 11) (r1 12) (r1 13) script := by
    rw [sp, a1, a2, a3]
    exact ⟨rfl, by rw [whole]; exact fits.1, (Source.input fr (bytes.1.mono fun _ s => s.1)
      (bytes.1.mono fun _ s => s.2)).enter fr (Nat.le_refl _) (by dsimp only; decide),
        ShaReply.reads rfl (by omega) bytes.2⟩
  have run := leafRun (s := ⟨pc1, r1, m1⟩) tools pc area cached deep even kind arg short room
  refine run.bind ?_
  rintro ⟨_, r2, m2⟩ ⟨back, digest, effect⟩
  obtain ⟨pc, sp2, g2⟩ := back
  dsimp only at pc sp2 g2 digest effect
  rw [ret] at pc
  subst pc
  rw [sp] at sp2 digest effect
  rw [g, thread] at g2
  have c := b.step (o := 8) (n := 64) (rs := []) ⟨effect.grown, effect.kept⟩ avoid.1 (by decide)
    (by decide)
  rw [Nat.zero_add] at c
  have Q := P.close (K := fun _ => False) (mine := []) c (by decide) nofun nofun nofun nofun .nil
    (fun _ _ _ _ => nofun)
  have keep2 := Phase.kept (K := fun _ => False) c
  simp only [or_false, List.nil_append] at Q keep2
  have image2 : Text.Mapped verify btcdRV64VerifyWitnessProgram m2 := fun i lt =>
    (keep2 _ (code.2.1.2 i lt)).2.trans (code.2.2 i lt)
  have low2 := (Q.body (qs := []) nofun).low
  -- The copy within the frame.
  refine RV64.Served.block (leafKeep code.1 image2 sp2 low2.1 low2.2.1) ?_
  rintro ⟨_, r3, m3⟩ ⟨pc, sp3, g3, writes, copy3⟩
  dsimp only at pc sp3 g3 writes copy3
  subst pc
  have wide : Changes [(f + word 0, 384)] m2 m3 := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact Inside.outside (q := (f + word 0, 384)) ⟨304, by simp [word], by dsimp only; decide⟩
      (off _ (.head _))
  have place (w : Nat × Word) (mem : w ∈ l) : (w.1 + 8 ≤ 304 ∨ 336 ≤ w.1) ∧ w.1 + 8 ≤ 432 := by
    have := avoid.2
    simp only [Avoids, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at this
    exact this w mem
  have Q3 := Q.local_ (l' := l) wide fun w mem => (writes.read (by
    have := place w mem
    exact .single (Segwit.gap_disjoint (by omega) (by omega) (by omega)))).trans (Q.words w mem)
  have keep3 := Q.local_kept wide
  have image3 : Text.Mapped verify btcdRV64VerifyWitnessProgram m3 := fun i lt =>
    (keep3 _ (code.2.1.2 i lt)).2.trans (image2 i lt)
  have low3 := (Q3.body (qs := []) nofun).low
  have own := Q3.owned _ (.head _)
  have whole' : DisjointRead (o + word 28) 32 f 432 := by
    have := (own.frame Q3.stage.frame (off := 0) (l := 432) le_rfl).flip
    rwa [show f + word 0 = f from BitVec.add_zero _] at this
  have held3 : readLE m3 (G.vm + 424) 8 = o :=
    (Taproot.read_kept (fun x mem => (keep3 x mem).2.trans (keep2 x mem).2) field).trans held
  -- The copy to the Taproot data.
  refine RV64.Served.block (leafStore code.1 image3 sp3 low3.1 low3.2.2
    (Q3.words (392, G.vm) known.2.2.2) P.stage.read P.stage.lined.1 held3 object
    own.write whole') ?_
  rintro ⟨_, r4, m4⟩ ⟨pc, sp4, g4, writes4, copy4⟩
  dsimp only at pc sp4 g4 writes4 copy4
  have Q4 := Phase.write (mine := [leafSlot o]) Q3 writes4 fun w mem => (place w mem).2
  have keep4 := Phase.write_kept (mine := [leafSlot o]) Q3 writes4
  refine next _ pc sp4 (g4.trans (g3.trans g2)) Q4
    (fun x mem => (keep4 x mem).2.trans ((keep3 x mem).2.trans (keep2 x mem).2)) fun i lt => ?_
  refine (copy4 i lt).trans ((copy3 i lt).trans ?_)
  rw [← digest]
  exact (reply_byte (len := 32) lt).symm

/-- The leaf hash is the only change of this part. -/
theorem leafAdded (S : Stage G ⟨f, d, 432⟩ s.mem) (start : G.start = s.mem)
    (words : FrameWords s.mem f l) (own : GoOwned G.p G.H ⟨f, d, 432⟩ G.I (o + word 28) 32 s.mem)
    (away : ∀ x, Hits (leafSlot o) x → Outside (home G) x)
    (pc : s.pc = verify + word 2540) (stack : s.regs 2 = f) (thread : s.regs 27 = G.g)
    (code : Linked G.p G.I s.mem (verify, btcdRV64VerifyWitnessProgram))
    (tools : TreeTools G.p lib G.H G.I s.mem e fee most)
    (cached : writerAssert.Cached G.p G.H s.mem) (deep : 8 ≤ e ∧ e + 120 ≤ d)
    (known : (224, text) ∈ l ∧ (152, word script.length) ∈ l ∧ (168, word size) ∈ l ∧
      (392, G.vm) ∈ l)
    (avoid : Avoids l 8 64 432 = true ∧ Avoids l 304 32 432 = true)
    (held : readLE s.mem (G.vm + 424) 8 = o)
    (field : Span G.I (G.vm + 424) 8) (object : Span G.p.readable o 1)
    (bytes : Span (Seen G.p G.I) text script.length ∧
      ∀ i (h : i < script.length), s.mem (text + word i) = script[i].toBitVec)
    (fits : script.length ≤ size ∧ size < 2 ^ 63)
    (short : (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (room : leafCost G.H fee ≤ G.H.room s.mem)
    (next : ∀ u, u.pc = verify + word 2728 → u.regs 2 = f → u.regs 27 = G.g →
      Phase G (Hits (leafSlot o)) f d 384 32 [leafSlot o] [] s.mem (leafCost G.H fee) l u.mem →
      (∀ i < 32, u.mem (o + word 28 + word i) = ((tapLeafHash 0xc0 script).getD i 0).toBitVec) →
      Served G.p lib post u) :
    Served G.p lib post s := by
  have none_ : (fun x => G.I x ∨ False) = G.I := by simp only [or_false]
  have P : Phase G (fun _ => False) f d 384 32 [leafSlot o] [leafSlot o] s.mem 0 l s.mem :=
    .start (qs := []) ⟨S, words, .refl, nofun⟩ nofun
      (fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact own)
      (fun r mem => ⟨mem, fun _ _ => by rw [start]⟩)
      ⟨List.pairwise_singleton _ _, fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact away⟩
  refine leafStored P pc stack thread (by rwa [none_]) (by rwa [none_]) cached deep known avoid
    held (by rwa [none_]) object (by rwa [none_]) fits short room
    fun u upc u2 u27 Q same hash => next u upc u2 u27 ?_ hash
  have one : (fun x => False ∨ ∃ r ∈ [leafSlot o], Hits r x) = Hits (leafSlot o) := by
    simp only [List.mem_singleton, exists_eq_left, false_or]
  rw [one, Nat.zero_add] at Q
  exact Q

end BtcLean.Impl.ISA.RV64.WitnessTree
