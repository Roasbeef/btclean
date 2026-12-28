import BtcLean.Impl.ISA.X86.GoParses
import BtcLean.Impl.ISA.X86.PayToHashWrong
import BtcLean.Impl.ISA.X86.WitnessStartDigest
import BtcLean.Impl.ISA.X86.WitnessStartRefused

/-!
  # The checks of a witness script in verifyWitnessProgram on x86-64

  Checked claims:
  * `parse_runs`: the digest of the last witness item is the program. The function returns
    an error exactly if this item does not parse as a script.
  * `hash_opens`: for a program of 32 bytes the function goes on with the script of the
    program, or it returns an error if there is none. The witness has any number of items.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (starts_empty starts_hash)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine texts)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link vm main wit cap : Word} {depth d fee e turn pay : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {v : Setup} {items rest : List Item}
  {x : Item} {program : List UInt8}

/-- A small number as a word. -/
theorem word_nat {n : Nat} (small : n < 2 ^ 63) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat]
  omega

/-- checkScriptParses accepted the last witness item, and the digest of this item is the
program. The function is at the return of that call. The other items are `rest`. -/
structure ScriptParsed (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat)
    (I : Word → Prop) (start : Memory) (vm main wit cap : Word) (v : Setup)
    (program : List UInt8) (items : List Item) (x : Item) (rest : List Item) (first : Memory)
    (t : State) : Prop where
  /-- The witness. -/
  split : items = x :: rest
  /-- The digest. -/
  hash : Sha256.sha256 x.bytes = program
  /-- The size of the script. -/
  short : x.bytes.length ≤ 10000
  /-- Its form. -/
  valid : Spend.Parses x.bytes
  /-- The place in the function. -/
  run : Runs (here + word long.parsed) sp g t
  /-- The answer of checkScriptParses. -/
  nil : t.regs 0 = 0
  /-- The frame and the changes. -/
  stage : Stage p H layout (v.writes vm main) sp g depth I start first
    (scripted x.ptr (word x.cap) x.bytes.length (spilled vm wit cap link items.length)) 0 t.mem
  /-- The inputs. -/
  given : Given p I t.mem wit v program items
  /-- The engine. -/
  engine : Engine p H ⟨sp, depth, layout.top⟩ I t.mem vm main (v.fields main)
  /-- The free row. -/
  free : Free p H ⟨sp, depth, layout.top⟩ I vm main v t.mem

/-- A script with these checks starts exactly if no other item is too long. -/
theorem ScriptParsed.starts {t : State} (size : program.length = 32)
    (h : ScriptParsed p H sp g link depth I start vm main wit cap v program items x rest first t) :
    ((∀ y ∈ rest, y.bytes.length ≤ 520) →
      Loop.Starts program (Loop.sent items) x.bytes (rest.map Item.bytes)) ∧
    ∀ script stack, Loop.Starts program (Loop.sent items) script stack →
      ∀ y ∈ rest, y.bytes.length ≤ 520 := by
  obtain rfl := h.split
  exact ⟨fun all => (starts_hash size).mpr ⟨h.hash, h.short, h.valid, rfl, rfl, all⟩,
    fun script stack starts => ((starts_hash size).mp starts).2.2.2.2.2⟩

/-- The last item has the right hash. -/
theorem parse_runs (T : Tools p lib H d fee e turn I start)
    (message : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ pay)
    (G : Given p I s.mem wit v program (x :: rest))
    (b : Stage p H layout (v.writes vm main) sp g depth I start first
      (scripted x.ptr (word x.cap) x.bytes.length
        (spilled vm wit cap link (x :: rest).length)) 0 s.mem)
    (E : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (F : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (deep : 360 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 746) sp g s) (r0 : (s.regs 0).truncate 8 = 1)
    (size : program.length = 32) (short : x.bytes.length ≤ 10000)
    (hash : Sha256.sha256 x.bytes = program) (rich : pay ≤ H.room s.mem) :
    Served p lib (fun t =>
      Refusal p H sp g link depth I start vm main v program (x :: rest) pay first t ∨
      ScriptParsed p H sp g link depth I start vm main wit cap v program (x :: rest) x rest first
        t) s := by
  have user := T.image.user
  have parser := T.image.code (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses)
    (by simp [texts])
  have next := T.image.code (btcdAMD64NextBase, btcdAMD64Next) (by simp [texts])
  obtain ⟨span, stored, fits, limit⟩ := G.witness.bytes x (.head _)
  have place := (input_apart b.kept E span).1
  refine .block (asks_parse b.kept E T.code user (by omega) run r0)
    fun t ⟨at1, t0, t3, t1, t7⟩ => ?_
  have room7 : x.bytes.length ≤ (t.regs 7).toNat ∧ (t.regs 7).toNat < 2 ^ 63 := by
    rw [t7, word_nat limit]
    exact ⟨fits, limit⟩
  by_cases valid : Spend.Parses x.bytes
  · refine .block (parses_call b.kept at1 parser next user T.image.opcodes (by omega) (by decide)
      t0 ⟨t3, t1⟩ (by omega) room7 place stored valid (of_decide_eq_true rfl) (by decide))
      fun u ⟨run, nil, k⟩ => .done (.inr ⟨rfl, hash, short, valid, run, nil, b.turn k,
        G.kept fun y mem => ?_, E.kept k, F.after k.effect.grown⟩)
    exact ((b.turn k).kept.frame.same y mem).trans (b.kept.frame.same y mem).symm
  have inner : 8 + (352 + d) ≤ depth := by omega
  have left := (at1.hidden b.kept.frame (by omega)).grown.room
  refine (PayToHash.parse_wrong T.error (at1.enter b.kept.frame parser inner (by decide)
    (by decide)) next parser user T.image.opcodes le_rfl t0 t1 (by omega) room7
    (t3 ▸ b.kept.passes at1 inner (by decide) place) (t3 ▸ b.kept.bytes at1 (by omega) place stored)
    valid message (by omega)).bind fun u ⟨back, bad, effect⟩ => ?_
  change Served p lib _ u
  have k := (b.kept.called at1 (by omega) effect (of_decide_eq_true rfl) (by decide)).forget
    (l' := [(384, 8, link)]) fun q one => by
      rw [List.mem_singleton.mp one]
      simp
  refine .block (declines k T.code user canonical (at1.back back) bad)
    fun w ⟨run, same, mem⟩ => .done (.inl ⟨run, ?_, by rwa [same], fun script stack starts =>
      valid ((starts_hash size).mp starts).2.2.1⟩)
  rw [mem]
  exact (b.turn k).weaken (by omega)

/-- The script hash program, up to the check of its other items. -/
theorem hash_opens (T : Tools p lib H d fee e turn I start)
    (message : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ pay)
    (G : Given p I s.mem wit v program items)
    (b : Stage p H layout (v.writes vm main) sp g depth I start first
      (spilled vm wit cap link items.length) 0 s.mem)
    (E : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (F : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (deep : 360 + d ≤ depth ∧ 8 + e ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 102) sp g s)
    (regs : s.regs 0 = vm ∧ s.regs 2 = v.data ∧ s.regs 6 = word v.size ∧ s.regs 3 = wit ∧
      s.regs 1 = word items.length)
    (size : program.length = 32) (rich : pay ≤ H.room s.mem) :
    Served p lib (fun t =>
      Refusal p H sp g link depth I start vm main v program items pay first t ∨
      ∃ x rest, ScriptParsed p H sp g link depth I start vm main wit cap v program items x rest
        first t) s := by
  have user := T.image.user
  have wide : v.size = 32 := G.size.1.trans size
  have few := G.few.1
  have most := message 0 (by decide)
  match items, few with
  | [], _ =>
    refine .block (misses ⟨run, b.kept, regs⟩ T.code wide rfl) fun t ⟨run, same⟩ => ?_
    rw [← same] at b rich
    exact (refused T empty_fills empty_ends (by decide) canonical (by omega) b
      (List.mem_of_getElem? (i := 4) rfl) run (by omega) (by omega)
      fun _ _ => starts_empty size).mono fun _ => .inl
  | x :: rest, few =>
    rw [List.length_cons] at few
    obtain ⟨span, stored, fits, limit⟩ := G.witness.bytes x (.head _)
    have table := G.witness.table
    have row := G.witness.rows.1
    rw [List.length_cons] at table
    have slot : Source p H _ _ _ _ := (input_apart b.kept E table).1
    refine .block (loads (n := rest.length) ⟨run, b.kept, regs⟩ T.code user wide rfl
      (by simp only [List.length_cons]; omega) (slot.part _ _ (by omega)) row)
      fun t ⟨run, same, t6, t8, t2⟩ => ?_
    rw [← same] at b E F G rich stored
    by_cases long : 10000 < x.bytes.length
    · refine .block (lengthy b.kept T.code run t6 long (by omega)) fun u ⟨run, same⟩ => ?_
      rw [← same] at b rich
      exact (refused T long_fills long_ends (by decide) canonical (by omega) b
        (List.mem_of_getElem? (i := 4) rfl) run (by omega) (by omega) fun script stack starts =>
          absurd ((starts_hash size).mp starts).2.1 (by omega)).mono fun _ => .inl
    refine .block (asks_hash b.kept T.code user (by omega) run t6 t8 t2 (by omega))
      fun u ⟨m, k1, at1, u0, u3, u1⟩ => ?_
    refine sum_call T.sha k1 at1 T.shaCode deep.2 (by decide) u0 u3
      (by rw [u1, word_nat limit]; exact ⟨fits, by omega⟩) (by omega)
      (k1.source (input_apart b.kept E span).1)
      (fun i lt => (k1.same (input_apart b.kept E span).1 i lt).trans (stored i lt))
      (of_decide_eq_true rfl) (by decide) fun w run k2 held => ?_
    have place := (input_apart b.kept E G.program.1).1
    have G2 := G.kept fun y mem =>
      (k2.frame.same y mem).trans (b.kept.frame.same y mem).symm
    refine (matched T.calls.compares (T.image.code (btcdAMD64MemEqualBase, btcdAMD64MemEqual)
      (by simp [texts])) (T.image.code (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody)
      (by simp [texts])) k2.rebase (E.kept k2) T.code user (by omega) run wide
      (Sha256.sha256_length _) size held (k2.source (size ▸ place)) G2.program.2).bind
      fun y ⟨run, k3, answer⟩ => ?_
    change Served p lib _ y
    have total := (b.turn k2).turn k3
    have G3 := G2.kept fun y mem => (k3.frame.same y mem).trans (k2.frame.same y mem).symm
    have E3 := (E.kept k2).kept k3
    have left := total.effect.grown.room
    have left2 := k2.effect.grown.room
    have left3 := k3.effect.grown.room
    by_cases hash : Sha256.sha256 x.bytes = program
    · rw [ite_eq_left hash] at answer
      exact (parse_runs T message G3 total E3 ((F.after k2.effect.grown).after k3.effect.grown)
        deep.1 canonical run answer size (by omega) hash (by omega)).mono
          fun _ => .imp_right fun h => ⟨x, rest, h⟩
    rw [ite_eq_right hash] at answer
    refine .block (differs total.kept T.code run answer) fun z ⟨run, same⟩ => ?_
    rw [← same] at total left3
    exact (refused T hash_fills hash_ends (by decide) canonical (by omega) total
      (List.mem_of_getElem? (i := 7) rfl) run (by omega) (by omega) fun script stack starts =>
        hash ((starts_hash size).mp starts).1).mono fun _ => .inl

end BtcLean.Impl.ISA.X86.WitnessStart
