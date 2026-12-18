// Check the selected input with the unmodified Bitcoin Core v28.0 libraries.
#include <primitives/transaction.h>
#include <script/interpreter.h>
#include <script/script_error.h>
#include <streams.h>
#include <util/strencodings.h>

#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

static_assert(SCRIPT_ERR_OK == 0 && SCRIPT_ERR_EVAL_FALSE == 2 && SCRIPT_ERR_EQUALVERIFY == 11);
static_assert(SCRIPT_ERR_SIG_DER == 23 && SCRIPT_ERR_WITNESS_UNEXPECTED == 42);

static unsigned int Flags(unsigned int index)
{
    unsigned int result{0};
    unsigned int bit{1};
    for (auto flag : {SCRIPT_VERIFY_P2SH, SCRIPT_VERIFY_DERSIG, SCRIPT_VERIFY_NULLDUMMY,
                      SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY, SCRIPT_VERIFY_CHECKSEQUENCEVERIFY,
                      SCRIPT_VERIFY_WITNESS, SCRIPT_VERIFY_TAPROOT}) {
        if (index & bit) result |= flag;
        bit <<= 1;
    }
    return result;
}

int main()
{
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in{line};
        std::string name, expected, raw, outputs;
        unsigned int index, go_word, core_word;
        if (!(in >> name >> index >> go_word >> core_word >> expected >> raw >> outputs) ||
            Flags(index) != core_word) {
            throw std::runtime_error("Invalid spend or Core flag word");
        }

        const auto tx_bytes = TryParseHex<unsigned char>(raw).value();
        const auto out_bytes = TryParseHex<unsigned char>(outputs).value();
        SpanReader tx_reader{tx_bytes};
        SpanReader out_reader{out_bytes};
        CMutableTransaction tx;
        tx_reader >> TX_WITH_WITNESS(tx);
        if (!tx_reader.empty() || tx.vin.size() != 3) {
            throw std::runtime_error("Invalid three-input transaction");
        }
        std::vector<CTxOut> prevouts(tx.vin.size());
        for (auto& output : prevouts) out_reader >> output;
        if (!out_reader.empty()) throw std::runtime_error("Trailing output bytes");
        const CTxOut credit = prevouts.at(2);
        const auto& selected = tx.vin.at(2);
        PrecomputedTransactionData data;
        data.Init(tx, std::move(prevouts), true);
        const MutableTransactionSignatureChecker checker(
            &tx, 2, credit.nValue, data, MissingDataBehavior::ASSERT_FAIL);

        ScriptError error = SCRIPT_ERR_UNKNOWN_ERROR;
        const bool ok = VerifyScript(selected.scriptSig, credit.scriptPubKey,
                                     &selected.scriptWitness, core_word, checker, &error);
        const std::string verdict = ok ? "true" : "false";
        if (ok != (error == SCRIPT_ERR_OK) || verdict != expected) {
            std::cerr << name << "/" << index << " expected " << expected
                      << ", got " << verdict << " error " << error << '\n';
            return 1;
        }
        std::cout << name << '\t' << index << '\t' << verdict << '\t' << error << '\n';
    }
    return std::cin.bad() ? 1 : 0;
}
