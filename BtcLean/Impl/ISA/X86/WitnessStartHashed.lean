import BtcLean.Impl.ISA.X86.GoParses
import BtcLean.Impl.ISA.X86.PayToHashWrong
import BtcLean.Impl.ISA.X86.WitnessStartDigest
import BtcLean.Impl.ISA.X86.WitnessStartPrices
import BtcLean.Impl.ISA.X86.WitnessStartRefused

/-!
  # A script hash program in verifyWitnessProgram on x86-64

  Checked claims:
  * `parsed_runs`: the digest of the last witness item is the program. The function
    runs this item as a script exactly if it parses and if the other items are short.
  * `hash_runs`: for a program of 32 bytes the function starts the script of the
    program, or it returns an error if there is none.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (starts_empty starts_hash)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine engineWrites texts)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link vm main wit cap : Word} {depth d fee e turn pay copy : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {v : Setup} {items rest : List Item}
  {x : Item} {program : List UInt8}

/-- A small number as a word. -/
theorem word_nat {n : Nat} (small : n < 2 ^ 63) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat]
  omega

/-- The last item has the right hash. -/
theorem parsed_runs (T : Tools p lib H d fee e turn I start) (P : Prices H pay copy)
    (G : Given p I s.mem wit v program (x :: rest))
    (b : Stage p H layout (engineWrites vm main) sp g depth I start first
      (scripted x.ptr (word x.cap) x.bytes.length
        (spilled vm wit cap link (x :: rest).length)) 0 s.mem)
    (E : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 360 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 746) sp g s) (r0 : (s.regs 0).truncate 8 = 1)
    (size : program.length = 32) (short : x.bytes.length ≤ 10000)
    (hash : Sha256.sha256 x.bytes = program) (rich : startCost H pay copy ≤ H.room s.mem) :
    Served p lib (Returned p H sp g link depth I start vm main v program (x :: rest)
      (startCost H pay copy) first) s := by
  have user := T.image.user
  have parser := T.image.code (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses)
    (by simp [texts])
  have next := T.image.code (btcdAMD64NextBase, btcdAMD64Next) (by simp [texts])
  have few := G.few
  rw [List.length_cons] at few
  obtain ⟨span, stored, fits, limit⟩ := G.witness.bytes x (.head _)
  obtain ⟨place, apart⟩ := input_apart b.kept E span
  have copies := P.stack rest.length (by omega)
  have most : startCost H pay copy = pay + (H.charge 96 + H.charge 24 + (copy + H.charge 24)) :=
    rfl
  refine .block (asks_parse b.kept E T.code user (by omega) run r0)
    fun t ⟨at1, t0, t3, t1, t7⟩ => ?_
  have room7 : x.bytes.length ≤ (t.regs 7).toNat ∧ (t.regs 7).toNat < 2 ^ 63 := by
    rw [t7, word_nat limit]
    exact ⟨fits, limit⟩
  by_cases valid : Spend.Parses x.bytes
  · refine .block (parses_call b.kept at1 parser next user T.image.opcodes (by omega) (by decide)
      t0 ⟨t3, t1⟩ (by omega) room7 place stored valid (of_decide_eq_true rfl) (by decide))
      fun u ⟨run, nil, k⟩ => ?_
    have total := b.turn k
    have left := k.effect.grown.room
    refine (delivers (.inr rfl) T.image T.code T.calls T.error T.needs (front := [x])
      (rest := rest) (script := x.bytes) (room := x.cap) (K := fun _ => False)
      total (E.kept k) (by omega) canonical run nil G.some' G.list G.old (G.witness.kept ?_) rfl
      rfl G.few.1 G.few.2 (by unfold listCost; omega) (k.source place) apart
      (fun i lt => (k.same place i lt).trans (stored i lt)) (fun i lt => .inl (span.2 i lt).2)
      ⟨fits, limit, by omega⟩ nofun).mono fun y ⟨run, b, out⟩ => ⟨run, b.weaken ?_, delivered ?_ ?_
        out⟩
    · exact fun y mem => ⟨mem,
        (total.kept.frame.same y mem).trans (b.kept.frame.same y mem).symm⟩
    · unfold listCost
      omega
    · exact fun all => (starts_hash size).mpr ⟨hash, short, valid, rfl, rfl, all⟩
    · exact fun script stack starts => ((starts_hash size).mp starts).2.2.2.2.2
  have inner : 8 + (352 + d) ≤ depth := by omega
  have left := (at1.hidden b.kept.frame (by omega)).grown.room
  refine (PayToHash.parse_wrong T.error (at1.enter b.kept.frame parser inner (by decide)
    (by decide)) next parser user T.image.opcodes le_rfl t0 t1 (by omega) room7
    (t3 ▸ b.kept.passes at1 inner (by decide) place) (t3 ▸ b.kept.bytes at1 (by omega) place stored)
    valid P.message (by omega)).bind fun u ⟨back, bad, effect⟩ => ?_
  change Served p lib _ u
  have k := (b.kept.called at1 (by omega) effect (of_decide_eq_true rfl) (by decide)).forget
    (l' := [(384, 8, link)]) fun q one => by
      rw [List.mem_singleton.mp one]
      simp
  refine .block (declines k T.code user canonical (at1.back back) bad)
    fun w ⟨run, same, mem⟩ => .done ⟨run, ?_, .inl ⟨by rwa [same], fun script stack starts =>
      valid ((starts_hash size).mp starts).2.2.1⟩⟩
  rw [mem]
  exact (b.turn k).weaken (by omega)

end BtcLean.Impl.ISA.X86.WitnessStart
