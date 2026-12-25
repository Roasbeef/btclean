import BtcLean.Impl.ISA.X86.GoParses
import BtcLean.Impl.ISA.X86.WitnessStartOutcome
import BtcLean.Impl.ISA.X86.WitnessStartTools

/-!
  # A key hash program in verifyWitnessProgram on x86-64

  Checked claims:
  * `key_parse`: the function passes the new script to checkScriptParses.
  * `key_runs`: for a program of 20 bytes and two witness items the function runs the
    P2PKH script of the program on these items, if they are not too long.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (starts_key)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.KeyHash (payCost pay_run)
open BtcLean.Impl.ISA.X86.PayToHash (Engine texts)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link vm main wit cap text : Word} {depth d fee e turn count : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {v : Setup} {items : List Item} {program : List UInt8}

/-- The function saves the slice of the new script and asks if it parses. -/
theorem key_parse
    (h : Kept p H layout sp g depth I start s.mem (spilled vm wit cap link count) 0 s.mem)
    (E : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 140) sp g s) (r0 : s.regs 0 = text)
    (r3 : s.regs 3 = 25) (r1 : s.regs 1 = 32) (r7 : s.regs 7 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem
        (short.slice text (word 32) 25 (spilled vm wit cap link count)) 0 m ∧
      Enters btcdAMD64CheckScriptParsesBase (here + word 201) sp g m u ∧ u.regs 0 = 0 ∧
      u.regs 3 = text ∧ u.regs 1 = word 25 ∧ u.regs 7 = word 32 := by
  have ex := code.1
  have text' := code.now h.frame
  dsimp only at text' ex
  refine from_pc run.pc ?_
  go_step text' run [r7]
  rw [ite_eq_right (by decide)]
  go_step text' run [r1]
  go_put user code h text' 184 8 (word 32) rfl
  go_step text' run [r3]
  go_put user code h text' 176 8 (word 25) rfl
  go_step text' run [r0]
  go_put user code h text' 232 8 text rfl
  have E := E.kept h
  go_step text' run [r0, r1, r3, known% h 392 8 vm, field% E 80 2 0]
  exact ⟨h.get user 392 8 (by decide), E.get user 80 2 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl, _,
    h.forget fun q mem => by simp only [List.mem_cons] at mem ⊢; tauto,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The key hash program. -/
theorem key_runs (T : Tools p lib H d fee e turn I start)
    (G : Given p I s.mem wit v program items)
    (b : Stage p H layout (v.writes vm main) sp g depth I start first
      (spilled vm wit cap link items.length) 0 s.mem)
    (E : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (F : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 102) sp g s)
    (regs : s.regs 0 = vm ∧ s.regs 2 = v.data ∧ s.regs 6 = word v.size ∧ s.regs 3 = wit ∧
      s.regs 1 = word items.length)
    (size : program.length = 20) (two : items.length = 2)
    (rich : payCost H + listCost H 2 ≤ H.room s.mem) :
    Served p lib (Returned p H sp g link depth I start vm main v program items
      (payCost H + listCost H 2) first) s := by
  have user := T.image.user
  have parser := T.image.code (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses)
    (by simp [texts])
  have next := T.image.code (btcdAMD64NextBase, btcdAMD64Next) (by simp [texts])
  have wide : v.size = 20 := G.size.1.trans size
  obtain ⟨k, eq⟩ : ∃ k, depth = 8 + k := ⟨depth - 8, by omega⟩
  have inner : 8 + k ≤ depth := by omega
  -- The script of the key hash.
  refine .block (asks_script ⟨run, b.kept, regs⟩ E T.code user (by omega) wide two)
    fun t ⟨at1, t0, t3, _⟩ => ?_
  have place := (input_apart b.kept E G.program.1).1
  rw [size] at place
  have left1 := (at1.hidden b.kept.frame (by omega)).grown.room
  refine (pay_run T.pay (at1.enter b.kept.frame T.pay.code inner (by decide) (by decide)) user
    (by omega) t3 size (by rw [t0]; exact b.kept.passes at1 inner (by decide) place)
    (by rw [t0]; exact b.kept.bytes at1 (by omega) (by rw [size]; exact place) G.program.2)
    (by omega)).bind fun u ⟨back, u3, u1, u7, new, stored, effect⟩ => ?_
  change Served p lib _ u
  generalize u0 : u.regs 0 = text at new stored
  have length := Spend.keyHashLength size
  have k1 := b.kept.called at1 (by omega) effect (of_decide_eq_true rfl) (by decide)
  rw [Nat.zero_add] at k1
  have new1 := new.before (at1.hidden b.kept.frame (by omega)).grown
  have away1 := new_apart F E new1
  have own1 := new1.owned b.kept.frame
  -- The parser accepts it.
  refine .block (key_parse k1.rebase (E.kept k1) T.code user (by omega) (at1.back back) u0 u3 u1
    u7) fun w ⟨m, k2, at2, w0, w3, w1, w7⟩ => ?_
  have own2 := own1.after k2.effect.grown
  have source2 : Source p H ⟨sp, depth, layout.top⟩ u.mem text 32 := .owned own1
  have stored2 : Stored text (Script.payToPubKeyHashScript program) m := fun i lt =>
    (k2.same source2 i (by omega)).trans (stored i lt)
  rw [← length] at k2 w1
  refine .block (parses_call k2 at2 parser next user T.image.opcodes (by omega) (by decide) w0
    ⟨w3, w1⟩
    (by omega) (by rw [w7, length]; decide)
    (PayToHash.source_front (.owned own2) (by rw [length]; decide)) stored2
    (Spend.keyHashParses size) (of_decide_eq_true rfl) (by decide)) fun x ⟨run, nil, k3⟩ => ?_
  -- The list and the stack.
  have total := (b.turn k1).turn k3
  have E3 := (E.kept k1).kept k3
  have grown := total.effect.grown
  have own3 := own1.after k3.effect.grown
  refine (delivers (.inl rfl) T.image T.code T.calls T.error T.needs (front := []) (rest := items)
    (script := Script.payToPubKeyHashScript program) (room := 32) (K := Hits (text, 32))
    total E3 deep canonical run nil (G.kept ?_) (by omega)
    ((F.after k1.effect.grown).after k3.effect.grown) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono
      fun y ⟨run, b, out⟩ => ⟨run, ?_, delivered ?_ ?_ out⟩
  · exact fun y mem => (total.kept.frame.same y mem).trans (b.kept.frame.same y mem).symm
  · have left := k1.effect.grown.room
    have left3 := k3.effect.grown.room
    rw [two]
    omega
  · exact PayToHash.source_front (.owned own3) (by rw [length]; decide)
  · exact fun r mem i lt => away1 r mem i (by omega)
  · exact fun i lt => (k3.same source2 i (by omega)).trans (stored i lt)
  · exact fun i lt => .inr (hits_offset (by omega))
  · rw [length]
    decide
  · intro y hit
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact ⟨(own3.safe.2 i lt).live, fun was => new1.free i lt (b.effect.grown.live _ was)⟩
  · have eq : 0 + payCost H + 0 + listCost H items.length = payCost H + listCost H 2 := by
      rw [two]
      omega
    rwa [eq] at b
  · exact fun all => (starts_key size).mpr ⟨two, rfl, rfl, all⟩
  · exact fun script stack starts => ((starts_key size).mp starts).2.2.2

end BtcLean.Impl.ISA.X86.WitnessStart
