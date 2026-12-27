import BtcLean.Impl.ISA.RV64.EngineTaprootCaller
import BtcLean.Impl.ISA.RV64.EngineTaprootMemory
import BtcLean.Impl.ISA.RV64.LoopTapAnswers
import BtcLean.Impl.ISA.RV64.LoopTapCrowded
import BtcLean.Impl.ISA.RV64.LoopTapInput
import BtcLean.Impl.ISA.RV64.LoopTapWhole

/-!
  # Taproot spends from NewEngine to the verdict on RV64

  NewEngine returned an engine with a Taproot output key. The caller then calls Execute.

  Checked claims:
  * `EngineCaller.runs_taproot`: Execute returns nil if and only if the Script rule accepts the
    spend. The theorem covers the key path and the script path, with every tapscript, control block
    and hash type. The witness can have any number of items. If a tapscript starts with more than
    1,000 of them, then the runtime must be able to move the table of the main stack. The hashes
    and the table of spent outputs can be at any place.
  * `EngineCaller.judges_taproot`: the same for a caller that passes the hashes.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (keyCost)
open BtcLean.Impl.ISA.RV64.WitnessTree (treeCost)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Serialize

variable {p : Permissions} {live I K : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {space room i need fee spare depth cost inner big e e' sum deep call most more price : Nat}
  {grow sign : Nat}
  {m : Memory} {r : Nat → Word} {old ra vm pair main alt n row method out q wit y : Word}
  {sig pk key : List UInt8} {lib : Library} {flags : Script.Flags} {s : State}
  {items : List Item} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {ok : Prop}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
    sig.length}

/-- The inputs of verifyWitnessProgram are inputs of Execute, and the word at offset 432 of the
engine is not one of them. -/
private theorem core_apart {K : Word → Prop} {x : Word}
    (apart : ∀ x, K x → 440 ≤ (x - vm).toNat) (mem : K x ∨ Hits (vm, 128) x) :
    ¬Hits (vm + 432, 8) x := by
  intro hit
  rcases mem with one | two
  · have := apart x one
    dsimp only [Hits] at hit
    bv_omega
  · dsimp only [Hits] at hit two
    bv_omega

/-- No byte of these inputs is in the header of the main stack. -/
private theorem core_header {K : Word → Prop} {x : Word}
    (apart : ∀ x, K x → 440 ≤ (x - vm).toNat) (mem : K x ∨ Hits (vm, 128) x) :
    ¬Hits (vm + 288, 24) x := by
  intro hit
  rcases mem with one | two
  · have := apart x one
    dsimp only [Hits] at hit
    bv_omega
  · dsimp only [Hits] at hit two
    bv_omega

/-- Script refuses a tapscript that starts with more than 1,000 items. -/
private theorem tapscript_crowded {spend : SpendContext} {witness inputs : List (List UInt8)}
    {control script : List UInt8}
    (split : (stripAnnex witness).reverse = control :: script :: inputs)
    (early : Spend.earlyVerdict key control script = none) (many : 1000 < inputs.length) :
    ¬verifyTaproot flags spend witness key = .ok () := fun rule =>
  absurd ((verifyTaproot_tapscript (ctx := ⟨flags, .base, spend.signatureChecker none none, []⟩)
    split early rfl).mp rule).1 (Nat.not_le.mpr many)

namespace EngineCaller

/-- verifyWitnessProgram decides the spend, and Execute returns this decision. -/
theorem finish {S' : Scripts} {pl : Place} {K L : Word → Prop} {start : Memory} {count : Nat}
    {inner' e'' : Nat}
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (N : LoopNeeds (startJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S' K start fee need grow
      sign) lib S V E ⟨coins.map Coin.output, i, tx⟩ i S' 0 depth cost inner' e'' sum)
    (two : pl.count = 2 ∧ pl.index = 0) (scripts : (S' 1).1 = 0x51 :: 0x20 :: key)
    (size : key.length = 32) (active : flags.witness = true ∧ flags.taproot = true)
    (D : Decides (Job.at_ (startJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S' K start fee
      need grow sign) S' 1) lib (opening a (r 27) vm pair L spare) i wit count space price ok
        s.mem)
    (rule : verifyTaproot flags ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i) key = .ok () ↔
      ok)
    (called : Called (Job.at_ (startJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S' K start fee
      need grow sign) S' 1) (opening a (r 27) vm pair L spare) ra (invoke s ra)) :
    Served p lib (Loop.Returned (startJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S' K start fee
      need grow sign) (opening a (r 27) vm pair L spare) ra
        (verifyScript flags ⟨coins.map Coin.output, i, tx⟩ [] (0x51 :: 0x20 :: key)
          (tx.inputWitness i) = .ok ()) (invoke s ra)) (invoke s ra) :=
  execute_decided (s := invoke s ra) two.1 (by change pl.index ≤ 1; omega) (N.listed (by
    change 1 < pl.count; omega)) N.turns.toEndNeeds N.checked N.entered
    (fun I m extra => (N.given I m extra).marked.2) N.rules.2 scripts size
    ⟨N.rules.1, active⟩ D rule ⟨rfl, rfl⟩ h.area.2 called

/-- Execute agrees with the full Script check on every engine with a Taproot output key and the
arguments of the signature hash. This covers the key path and the script path. -/
theorem runs_taproot
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e' sum fee need)
    (P : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e' sum
      inner need deep big)
    (A : TaprootTools p lib H I m (r 27) (r 16) items cost inner fee need big spare e call most
      more)
    (long : TaprootLong p lib H items fee need big spare call more)
    (stack : need + 256 ≤ a.depth) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (none' : sig = []) (found : witnessProgram? pk = some (1, key)) (size : key.length = 32)
    (active : flags.witness = true ∧ flags.taproot = true)
    (ret : Rested false (words (word 1) (r 10 + 2) (word key.length) (r 12 + -2)) I vm pair
      main alt r y m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem) (wide : ∀ x, I x → K x)
    (enough : 10000 * fee + spare ≤ H.room s.mem)
    (leaf : LeafBase p (coreInputs K vm) s.mem vm ⟨coins.map Coin.output, i, tx⟩ most) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨grow, sign, fees, price, rich⟩ := A.heap
  have N := h.needs (grow := grow) (sign := sign) G ret arrival wide
  have W := P.call_needs (grow := grow) (sign := sign) (flags := flags) (pk := pk) (fee := fee)
    (need := need) ret arrival wide
  have room := G.deep.2.2.2.2
  have tight := A.stack
  have base := G.deep.1
  have depths : e + 904 ≤ 384 + (a.depth - 640) := by omega
  have M (heap : Memory) := h.taproot_memory P found ret arrival wide leaf (heap := heap)
  have M0 := M s.mem (fun _ _ => rfl) fun _ _ => rfl
  have shape : pk = 0x51 :: 0x20 :: key := by
    have := (later_shape found (by decide)).1
    rw [size] at this
    exact this
  have called := h.called (grow := grow) (sign := sign) ret arrival (ra := ra) (fee := fee)
    (spare := spare) (k := 1) (by rw [none']; rfl) stack
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right fee (h.given_good _).1) spare) enough)
    (.inr (later_bare found (by decide))) wide
  have sub (x : Word) (mem : coreInputs K vm x) :
      taken vm pair K x ∧ ¬Hits (vm + 432, 8) x :=
    ⟨mem.imp_right fun hit => .inr ⟨(vm, 128), .head _, hit⟩,
      core_apart arrival.engine.apart mem⟩
  have guard (x : Word) (hit : Hits (r 27 + 16, 8) x) : 440 ≤ (x - vm).toNat := by
    obtain ⟨j, lt, rfl⟩ := hit.offset
    exact arrival.engine.apart _ (wide _ (A.bound.2 j lt))
  have many : word (items.map Item.bytes).reverse.length = word items.length := by
    rw [List.length_reverse, List.length_map]
  have same : tx.inputWitness i = (items.map Item.bytes).reverse := P.same
  have verdict : (scriptCheck flags coins i tx = true) = (verifyScript flags
      ⟨coins.map Coin.output, i, tx⟩ [] (0x51 :: 0x20 :: key) (tx.inputWitness i) = .ok ()) :=
    propext (scriptCheck_iff (first := []) (second := 0x51 :: 0x20 :: key) ordered selected spent
      (none' ▸ left) (shape ▸ right))
  have list := arrival.list.read
  have free : Spare (Job.at_ (startJob p H flags ⟨coins.map Coin.output, i, tx⟩
      (spot vm pair main alt at_.script at_.cap) (given sig pk at_.script at_.cap r)
        (headless vm (taken vm pair K)) s.mem fee need grow sign)
          (given sig pk at_.script at_.cap r) 1)
      (opening a (r 27) vm pair K spare) 2 s.mem :=
    ⟨(congrArg (readLE s.mem · 8) (BitVec.add_assoc vm 128 16)).symm.trans
        ret.fields.list.1.2.2, ⟨ret.lined.2.1, list.1⟩,
      ⟨list.1, fun k lt => ⟨list.2 k lt, .inr (.inl (hits_offset (a := pair) (n := 48) lt))⟩⟩,
      .inl ⟨rfl, rfl⟩, fun _ mem => absurd mem List.not_mem_nil⟩
  -- The cases in which verifyWitnessProgram decides.
  have freed : Freed (Job.at_ (startJob p H flags ⟨coins.map Coin.output, i, tx⟩
      (spot vm pair main alt at_.script at_.cap) (given sig pk at_.script at_.cap r)
        (headless vm (taken vm pair K)) s.mem fee need grow sign)
          (given sig pk at_.script at_.cap r) 1)
      (opening a (r 27) vm pair K spare) :=
    ⟨fun J heap extra x mem => ⟨⟨(extra x mem).1, mem.2⟩, (extra x mem).2⟩,
      guard_headless arrival⟩
  have decided {price : Nat} {ok : Prop}
      (answer : ∀ (w' : Turn) (m' heap : Memory) (link : Word) (cost : Nat) (r' : Nat → Word),
        w'.a = a → w'.g = r 27 → (∀ x, taken vm pair K x → w'.I x) →
        Passing (Job.at_ (startJob p H flags ⟨coins.map Coin.output, i, tx⟩
          (spot vm pair main alt at_.script at_.cap) (given sig pk at_.script at_.cap r)
            (headless vm (taken vm pair K)) s.mem fee need grow sign)
              (given sig pk at_.script at_.cap r) 1)
          w' (btcdRV64ExecuteLoopBase + word 40) link 2
            (turnWords (spot vm pair main alt at_.script at_.cap)) cost m' heap →
        TapCalled (Job.at_ (startJob p H flags ⟨coins.map Coin.output, i, tx⟩
          (spot vm pair main alt at_.script at_.cap) (given sig pk at_.script at_.cap r)
            (headless vm (taken vm pair K)) s.mem fee need grow sign)
              (given sig pk at_.script at_.cap r) 1) w' m' heap →
        (∀ x, taken vm pair K x → heap x = s.mem x) →
        (∀ x, Hits (vm + 384, 48) x → heap x = s.mem x) →
        TaprootMemory p I (coreInputs K vm) m heap vm wit space items key flags
          ⟨coins.map Coin.output, i, tx⟩ most (r 16) →
        r' 1 = btcdRV64EngineStepBase + word 768 → r' 2 = w'.a.sp - word 256 → r' 27 = w'.g →
        (r' 10 = vm ∧ r' 11 = wit ∧ r' 12 = word (items.map Item.bytes).reverse.length ∧
          r' 13 = word space) →
        price ≤ H.room heap →
        Served p lib (Answer (Job.at_ (startJob p H flags ⟨coins.map Coin.output, i, tx⟩
          (spot vm pair main alt at_.script at_.cap) (given sig pk at_.script at_.cap r)
            (headless vm (taken vm pair K)) s.mem fee need grow sign)
              (given sig pk at_.script at_.cap r) 1)
          w' price ok heap) ⟨btcdRV64VerifyWitnessProgramBase, r', heap⟩)
      (rule : verifyTaproot flags ⟨coins.map Coin.output, i, tx⟩ (items.map Item.bytes).reverse
        key = .ok () ↔ ok) (cheap : 3 * H.charge 24 + price ≤ spare) :
      Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
    have run := h.finish (price := price) (ok := ok) N ⟨rfl, rfl⟩ shape size active {
      freed := freed
      input := h.witness_slice P ret arrival wide
      found := M0.found
      free := free
      deep := by change 640 ≤ a.depth; omega
      answer := fun w' m' heap link cost r' sa sg more pass Q one two_ ret' st th args left' =>
        answer w' m' heap link cost r' sa sg more pass Q one two_ (M heap one two_) ret'
          (by rw [sa]; exact st) (th.trans sg.symm)
          ⟨args.1, args.2.1, args.2.2.1.trans many.symm, args.2.2.2⟩ left'
      rich := cheap } (by rw [same]; exact rule) called
    rw [← verdict] at run
    exact run.mono fun _ done => h.judged ⟨rfl, rfl⟩ done
  unfold taprootBudget tapReserve at rich
  have inputs {w' : Turn} (more : ∀ x, taken vm pair K x → w'.I x) (x : Word)
      (mem : coreInputs K vm x) : w'.I x ∧ ¬Hits (vm + 432, 8) x :=
    ⟨more x (sub x mem).1, (sub x mem).2⟩
  match split : (stripAnnex (items.map Item.bytes).reverse).reverse with
  | [] =>
    rw [split] at rich
    have dry := stripped_nil (List.reverse_eq_nil_iff.mp split)
    refine decided (price := H.charge 24) (ok := False)
      (fun w' m' heap link cost r' sa sg more pass _ _ _ M ret' st th args left' => ?_)
      (by rw [dry]; exact iff_false_intro verifyTaproot_nil) (by dsimp only at rich; omega)
    have none_ : items = [] := by simpa using dry
    have width : readLE heap (vm + 400) 8 = word 32 := by
      have := M.output.size
      rwa [BitVec.add_assoc, size] at this
    exact pass.vacant (prog := readLE heap (vm + 392) 8) (room := space)
      (N.turns.toEndNeeds.at_ (Nat.zero_le _)) (by rw [sa]; omega) (by rw [sa]; exact h.area.2)
      W.code ⟨arrival.engine.read, M.aligned, rfl, M.found, width, M.version⟩
      ⟨by
        change readLE heap vm 4 &&& 65536 ≠ 0
        rw [M.flagged]
        have on := active.2
        revert on
        generalize flags = f
        cases f
        decide +revert +kernel, M.plain.2⟩ left' ret' st th
      ⟨args.1, args.2.1, by rw [args.2.2.1, none_]; rfl, args.2.2.2⟩
  | [one] =>
    rw [split] at rich
    dsimp only at rich
    have alone : stripAnnex (items.map Item.bytes).reverse = [one] := by
      rw [← List.reverse_reverse (stripAnnex _), split]
      rfl
    refine decided (fun w' m' heap link cost r' sa sg more pass _ _ _ M ret' st th args left' =>
      pass.keyed (by rw [sa]; omega) (by rw [sa]; exact h.area.2)
        (by rw [sa]; exact M.keyed P A size active.2 alone (by omega)) (inputs more)
        (by rw [sg]; exact guard) (A.cached heap (le_trans ?_ left')) left' ret' st th
        ⟨args.1, args.2.1, args.2.2.1⟩) (by rw [Spend.verifyTaproot_keyPath alone]) rich
    change H.charge 24 ≤ keyCost H call _
    unfold keyCost Taproot.spendCost
    omega
  | control :: script :: inner_ =>
    rw [split] at rich
    dsimp only at rich
    cases early : Spend.earlyVerdict key control script with
    | some ok =>
      refine decided (fun w' m' heap link cost r' sa sg more pass _ _ _ M ret' st th args left' =>
        pass.early (by rw [sa]; omega) (by rw [sa]; exact h.area.2)
          (by rw [sa, sg]; exact M.treed P A size active.2 split (by omega)) (inputs more)
          (by rw [sg]; exact guard) (A.cached heap (le_trans ?_ left')) early left' ret' st th
          ⟨args.1, args.2.1, args.2.2.1⟩) (Spend.earlyVerdict_rule split early)
        (by
          change 3 * H.charge 24 + treeCost H call more control ≤ spare
          unfold leafPrice at rich
          omega)
      change H.charge 24 ≤ treeCost H call _ control
      unfold treeCost WitnessTree.earlyCost WitnessTree.checkCost
      omega
    | none =>
      obtain ⟨x, here, eq⟩ := script_item split
      have less : inner_.length + 2 ≤ items.length := by
        have one := congrArg List.length split
        have two : (stripAnnex (items.map Item.bytes).reverse).length ≤ items.length := by
          unfold stripAnnex
          split <;> simp
        simp only [List.length_reverse, List.length_cons] at one
        omega
      by_cases thin : inner_.length ≤ 1000
      swap
      · -- btcd refuses a tapscript that starts with more than 1,000 items.
        obtain ⟨d, rate, L, rich'⟩ := long (by omega)
        unfold taprootBudget at rich'
        rw [split] at rich'
        dsimp only at rich'
        have pay : 3 * inner_.length * rate ≤ 3 * items.length * rate :=
          Nat.mul_le_mul_right rate (by omega)
        refine decided (price := crowdPrice H call more rate inner_.length control) (ok := False)
          (fun w' m' heap link cost r' sa sg more' pass Q one two_ M ret' st th args
            left' => ?_)
          (iff_false_intro (tapscript_crowded split early (by omega)))
          (by unfold crowdPrice; omega)
        have V := h.program_input P ret arrival (k := 1) (d := 2) (program := key)
          (by decide) (by decide) (by omega) (by change pk.drop 2 = key; rw [shape]; rfl) wide
        have header (x : Word) (mem : I x) : ¬Hits (vm + 288, 24) x := fun hit => by
          have := arrival.engine.apart x (wide x mem)
          dsimp only [Hits] at hit
          bv_omega
        have W' : Witnessed p (headless vm w'.I) heap wit items := P.witness.kept fun x mem =>
          ⟨⟨more' x (.inl (wide x mem)), header x mem⟩, (M.older x mem).2⟩
        have word_ {off : Nat} (low : off + 8 ≤ 48) :
            readLE m' (vm + (384 + word off)) 8 = readLE heap (vm + (384 + word off)) 8 := by
          have E := pass.ready.holds.engine
          have := read_part (heap := m') (m := heap) (b := vm + 384) (n := 48)
            (fun x hit => (pass.fields x hit).symm) (E.read.field 384 48 (by decide)).1 low
          rwa [BitVec.add_assoc] at this
        obtain ⟨k, few, count⟩ := Q.count
        have VN := W.verify N
        have CN := W.crosses N rfl L
        refine (pass.crowded Q.free Q.listed ⟨VN.code, VN.deep, VN.cached, VN.turns, VN.copies⟩
          (freed.more more' sg) ⟨CN.three, CN.code, CN.stack, CN.grows, CN.price, CN.deep⟩
          (V.steady fun x mem => ⟨more' x mem, one x mem⟩) W' rfl (by omega)
          L.few (P := ⟨?_, ?_⟩) (show SigVersion.base ≠ .tapscript by decide) Q.done count few
          (by rw [sa]; exact h.area.2)
          (by rw [sa, sg]; exact M.treed P A size active.2 split depths) (inputs more')
          (by rw [sg]; exact guard) (A.cached heap (le_trans ?_ left')) early left' ret' st th
          args).mono fun t out => .inr ⟨id, out⟩
        · refine (word_ (off := 8) (by decide)).trans (Eq.trans ?_ (ret.fields.program 1))
          have := read_part two_ (off := 8) (k := 8)
            (arrival.engine.read.field 384 48 (by decide)).1 (by decide)
          rwa [BitVec.add_assoc] at this
        · exact (word_ (off := 0) (by decide)).trans M.version
        · change H.charge 24 ≤ crowdPrice H call more rate inner_.length control
          unfold crowdPrice
          omega
      have cover := headless_covers arrival ret.separate wide
      have within {J : Word → Prop} {heap : Memory}
          (extra : ∀ x, headless vm (taken vm pair K) x → J x ∧ heap x = s.mem x)
          (x : Word) (mem : I x) : J x ∧ heap x = m x :=
        ⟨(extra x (cover.old x mem)).1, (extra x (cover.old x mem)).2.trans
          (ret.same x mem)⟩
      have core (x : Word) (mem : coreInputs K vm x) :
          headless vm (taken vm pair K) x :=
        ⟨(sub x mem).1, core_header arrival.engine.apart mem⟩
      have input := h.program_input P ret arrival (k := 1) (d := 2) (program := key)
        (by decide) (by decide) (by omega) (by change pk.drop 2 = key; rw [shape]; rfl) wide
      refine (N.tapped_accepts (w := opening a (r 27) vm pair K spare)
        (s := invoke s ra) W (key := key) (control := control) (script := script)
        (inputs := inner_) (I := coreInputs K vm) (prog := r 10 + 2) (wit := wit)
        (room := space) (deep' := e + 568) (below := e + 88) (e' := e) (fee := call)
        (most := most) (more := more) {
          base := fun J heap extra => leaf.steady fun x mem => extra x (core x mem)
          calls := fun J heap extra => ⟨A.build.carry (fun x mem => (within extra x mem).1)
            (fun x mem => (within extra x mem).2) (by omega), fun t mem => (A.texts t mem).move
              (fun x mem => (within extra x mem).1) fun x mem => (within extra x mem).2⟩
          cache := fun J heap extra => by
            have seen := leaf.fields.field 16 8 (by decide)
            rw [BitVec.add_assoc, show (72 : Word) + word 16 = 88 by decide] at seen
            change SigCache.TapCache p lib H e most call _ heap (readLE heap (vm + 88) 8)
            rw [read_kept (fun x mem => (extra x (core x mem.2)).2) seen, ret.caches.1]
            exact A.cache.now (fun x mem => ⟨mem.1, (within extra x mem.2).1⟩)
              fun x mem => (within extra x mem.2).2
          null := A.null
          cached := fun heap le => A.cached heap le
          stack := ⟨A.stack.1, le_rfl,
            (Nat.le_of_eq (Nat.add_left_comm 1280 e 568)).trans A.stack.2⟩
          price := price
          fees := eq ▸ fees x here } {
          at_ := ⟨input, ⟨ret.fields.program 1, ret.fields.program 0⟩,
            free⟩
          asked := fun heap one two_ => (M heap one two_).treed P A size active.2 split depths
          sub := sub
          guard := guard
          early := early
          parsed := early_parses early
          base := fun J heap extra => leaf.steady fun x mem => extra x (core x mem)
          null := A.null
          short := fun l found => by
            obtain ⟨y, mem, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp
              (List.mem_of_getLast? ((Script.Taproot.annex?_eq_some_iff _ l).mp found).2.1))
            have := A.short.2 y mem
            omega
          weight := A.small.2
          rich := by
            change script.length * fee + (grow * (2 * script.length + 1024) + sign *
              ((witnessSerializedSize (items.map Item.bytes).reverse + 50) / 50 + 1)) +
              3 * H.charge 24 + (3 * H.charge 24 + leafPrice H call more control +
                (WitnessKeyHash.payCost H + (H.charge 96 + H.charge 24 + big + H.charge 24))) ≤
                  spare
            omega } ⟨rfl, rfl, none'⟩ shape thin active ⟨rfl, rfl⟩ h.area.2 called ordered
        selected spent left right P.same).mono fun _ done => h.judged ⟨rfl, rfl⟩ done

/-- Execute agrees with the full Script check for a caller that passes the hashes. The table has the
output that the source of the caller gave. -/
theorem judges_taproot
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e' sum fee need)
    (P : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e' sum
      inner need deep big)
    (A : TaprootCaller p lib live I respond H a (10000 * fee + spare) m r old at_.script
      (word sig.length) at_.cap n row method out ⟨coins.map Coin.output, i, tx⟩ items cost inner fee
      need big spare e call most more)
    (long : TaprootLong p lib H items fee need big spare call more)
    (stack : need + 256 ≤ a.depth) (inside : (r 14).toNat < n.toNat)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (none' : sig = []) (found : witnessProgram? pk = some (1, key)) (size : key.length = 32)
    (active : flags.witness = true ∧ flags.taproot = true)
    (ret : Built false (words (word 1) (r 10 + 2) (word key.length) (r 12 + -2)) rest p live
      respond old vm pair main alt r m at_.script (word sig.length) at_.cap s)
    (own : Built false (words (word 1) (r 10 + 2) (word key.length) (r 12 + -2))
      (SourcedAt p live respond old m r n row method out q) p live respond old vm pair main alt r m
      at_.script (word sig.length) at_.cap s)
    (tab : Tabled p live old r n out vm q s.mem) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨arrival, enough⟩ := A.later _ _ _ _ _ _ _ own tab
  exact h.runs_taproot G P A.toTaprootTools long stack ordered selected spent left right none' found
    size active (h.rested ret) arrival (fun _ => .inl) enough (A.base h inside ret arrival tab)

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
